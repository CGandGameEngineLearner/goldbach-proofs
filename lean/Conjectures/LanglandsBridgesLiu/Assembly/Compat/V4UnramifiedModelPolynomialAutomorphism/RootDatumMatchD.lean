-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchD.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 3d476492ac6078dbe03048c3dc5e21c1d535488fb1889ce54836e232fe816216.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchC

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing ResearchSupport.Defs.Ramanujan.PinOnlyC3

/-- Triangularity uniqueness for a pinned pair `(U, V, b)` in `GL_m(k)`:
if `V s * b z * U t = V u * b z' * U v`, then `t = v` and `b z = b z'`. -/
lemma pair_bruhat_unique {k : Type} [Field k] {m r : ℕ}
    (w : Fin m → Fin r → ℤ) (α β : Fin r → ℤ) (hpair : PinCheck.dot α β = 2)
    (U V : k → (Matrix (Fin m) (Fin m) k)ˣ) (b b' : kˣ →* (Matrix (Fin m) (Fin m) k)ˣ)
    (hU_add : ∀ x y, U (x + y) = U x * U y) (hU_zero : U 0 = 1) (hU_inj : Function.Injective U)
    (hV_add : ∀ x y, V (x + y) = V x * V y) (hV_zero : V 0 = 1)
    (hU_wt_all : ∀ x i j, (U x).val i j ≠ 0 → ∃ d : ℕ, w i - w j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (U x).val i j = 1))
    (hU_diag : ∀ x i, (U x).val i i = 1)
    (hV_wt_all : ∀ x i j, (V x).val i j ≠ 0 → ∃ d : ℕ, w i - w j = -((d : ℤ) • α) ∧ (d = 0 → i = j ∧ (V x).val i j = 1))
    (hb_diag : ∀ z : kˣ, ∀ i j, (b z).val i j ≠ 0 → i = j)
    (hb'_diag : ∀ z : kˣ, ∀ i j, (b' z).val i j ≠ 0 → i = j)
    (hb_V : ∀ z : kˣ, ∀ y : k, b z * V y = V (y / z.val ^ 2) * b z)
    (s t u v : k) (z z' : kˣ)
    (h : V s * b z * U t = V u * b' z' * U v) : t = v := by
  let ht : Fin m → ℤ := fun i => PinCheck.dot (w i) β
  have hdot_pos : ∀ (i j : Fin m) (d : ℕ), w i - w j = (d : ℤ) • α → ht i - ht j = 2 * (d : ℤ) := by
    intro i j d hd
    have h1 : PinCheck.dot (w i - w j) β = PinCheck.dot ((d : ℤ) • α) β := by rw [hd]
    have hL : PinCheck.dot (w i - w j) β = ht i - ht j := by
      simp [PinCheck.dot, ht, sub_mul, Finset.sum_sub_distrib]
    have hR : PinCheck.dot ((d : ℤ) • α) β = 2 * (d : ℤ) := by
      calc PinCheck.dot ((d : ℤ) • α) β
          = (d : ℤ) * PinCheck.dot α β := by simp [PinCheck.dot, Finset.mul_sum, mul_assoc]
        _ = 2 * (d : ℤ) := by rw [hpair]; ring
    linarith
  have hU_neg : ∀ x, (U x)⁻¹ = U (-x) := fun x =>
    eq_inv_of_mul_eq_one_right (by rw [← hU_add, add_neg_cancel, hU_zero]) |>.symm
  have hV_neg : ∀ x, (V x)⁻¹ = V (-x) := fun x =>
    eq_inv_of_mul_eq_one_right (by rw [← hV_add, add_neg_cancel, hV_zero]) |>.symm
  have hU_eq : U (t - v) = V ((u - s) * z.val ^ 2) * ((b z)⁻¹ * b' z') := by
    have h1 : U t * (U v)⁻¹ = (b z)⁻¹ * ((V s)⁻¹ * V u) * b' z' := by
      have := congrArg (fun x => (b z)⁻¹ * (V s)⁻¹ * x * (U v)⁻¹) h
      simpa [mul_assoc] using this
    rw [hU_neg, ← hU_add, show t + -v = t - v from (sub_eq_add_neg t v).symm,
      hV_neg, ← hV_add, show -s + u = u - s from by ring] at h1
    rw [h1, ← map_inv, hb_V z⁻¹ (u - s), mul_assoc]
    congr 2; rw [Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul]
  have hRHS_low : ∀ i j, (V ((u - s) * z.val ^ 2) * ((b z)⁻¹ * b' z')).val i j ≠ 0 → ht i ≤ ht j := by
    intro i j hne
    change (∑ l, (V ((u - s) * z.val ^ 2)).val i l * ((b z)⁻¹ * b' z').val l j) ≠ 0 at hne
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hlj : l = j := by
      have hne' := right_ne_zero_of_mul hl
      change (∑ q, ((b z)⁻¹).val l q * (b' z').val q j) ≠ 0 at hne'
      obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      rw [← map_inv] at hq
      exact (hb_diag z⁻¹ l q (left_ne_zero_of_mul hq)).trans (hb'_diag z' q j (right_ne_zero_of_mul hq))
    subst hlj
    obtain ⟨d, hd, _⟩ := hV_wt_all _ i l (left_ne_zero_of_mul hl)
    have hneg : w l - w i = (d : ℤ) • α := by rw [← neg_sub, hd, neg_neg]
    have hd' := hdot_pos l i d hneg
    omega
  have hU_one : U (t - v) = 1 := by
    apply Units.ext; apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [hU_diag]
    · change (U (t - v)).val i j = (1 : Matrix (Fin m) (Fin m) k) i j
      rw [Matrix.one_apply_ne hij]
      by_contra hne
      obtain ⟨d, hd, hd0⟩ := hU_wt_all (t - v) i j hne
      have hd_pos := hdot_pos i j d hd
      have hle : ht i ≤ ht j := hRHS_low i j (by rw [← hU_eq]; exact hne)
      have hd_eq : d = 0 := by omega
      exact hij (hd0 hd_eq).1
  exact sub_eq_zero.mp (hU_inj (hU_one.trans hU_zero.symm))

/-- Extract the underlying polynomial unit `p` of a `RootMap` with exact `T`-equivariance. -/
lemma rootMap_poly_equivariant {K : Type} [Field K] [IsAlgClosed K] {m r : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ}
    {T : TorusChart r G} {w : Fin m → Fin r → ℤ} {α : Fin r → ℤ}
    (ht : ∀ t, (T.t t).val = torUnit w t)
    {u : K → (Matrix (Fin m) (Fin m) K)ˣ}
    (hu : RootMap T G α u) :
    ∃ p : (Matrix (Fin m) (Fin m) (Polynomial K))ˣ,
      (∀ x : K, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p = u x) ∧
      (∀ (s : Fin r → Kˣ) (x : K),
        torUnit w s * Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p * (torUnit w s)⁻¹ =
          Units.map ((Polynomial.evalRingHom ((∏ l : Fin r, (s l : K) ^ α l) * x)).mapMatrix.toMonoidHom) p) := by
  obtain ⟨Y, g, _, _, _, _, hg⟩ := FL.from_rootMap hu
  have hev : ∀ x : K, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) g = u x := fun x =>
    Units.ext (Matrix.ext fun i j => by
      have h := congrArg (fun M : (Matrix (Fin m) (Fin m) K)ˣ => M.val i j) (hg x)
      simpa [FL.plug, FL.polyVal, Polynomial.aeval_def] using h)
  refine ⟨g, hev, fun s x => ?_⟩
  rw [hev x, hev _]
  have h := hu.2.2.2.2.2.2 s x
  have hts : T.t s = torUnit w s := Units.ext (ht s)
  have hwt : (wtEval α s : K) = ∏ l : Fin r, (s l : K) ^ α l := by
    change (Units.coeHom K) (∏ l, s l ^ α l) = _
    rw [map_prod]; exact Finset.prod_congr rfl fun l _ => Units.val_zpow_eq_zpow_val _ _
  rw [hts, hwt] at h
  exact h

/-- Coroot one-parameter subgroup `z ↦ torUnit w (coEval β z)` as a `MonoidHom`. -/
def corootHom {K : Type} [Field K] {m r : ℕ} (w : Fin m → Fin r → ℤ) (β : Fin r → ℤ) :
    Kˣ →* (Matrix (Fin m) (Fin m) K)ˣ where
  toFun z := torUnit w (coEval β z)
  map_one' := Units.ext (Matrix.ext fun i j => by by_cases hij : i = j <;> simp [coEval, torUnit, diagUnit, hij])
  map_mul' z₁ z₂ := Units.ext (Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [torUnit, diagUnit, coEval, Units.val_mul,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      have : (∏ a : Fin r, ((z₁ * z₂) ^ β a) ^ w i a) =
          (∏ a : Fin r, (z₁ ^ β a) ^ w i a) * (∏ a : Fin r, (z₂ ^ β a) ^ w i a) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => by rw [mul_zpow, mul_zpow]
      exact congrArg Units.val this
    · simp [torUnit, diagUnit, Units.val_mul, Matrix.diagonal_apply_ne _ hij])

/-- Reduce a matrix unit `g ∈ GL_m(E)` with entries and inverse entries in `OE` modulo `m_OE`. -/
def matRedOE {E Γ₀ k : Type} [Field E] [LinearOrderedCommGroupWithZero Γ₀] [Field k] {m : ℕ}
    (v : Valuation E Γ₀) (red_OE : v.valuationSubring →+* k)
    (g : (Matrix (Fin m) (Fin m) E)ˣ)
    (hle : ∀ i j, v (g.val i j) ≤ 1) (hlei : ∀ i j, v (g.inv i j) ≤ 1) :
    (Matrix (Fin m) (Fin m) k)ˣ :=
  have hsum : ∀ (A B : Matrix (Fin m) (Fin m) E),
      (∀ i j, v (A i j) ≤ 1) → (∀ i j, v (B i j) ≤ 1) →
      ∀ (i j : Fin m) (s : Finset (Fin m)), v (∑ l ∈ s, A i l * B l j) ≤ 1 := by
    intro A B hA hB i j s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (v.map_add_le_max' _ _).trans (max_le
        ((v.map_mul (A i a) (B a j)).trans_le (mul_le_one₀ (hA i a) (zero_le') (hB a j))) ih)
  ⟨Matrix.of fun i j => red_OE ⟨g.val i j, hle i j⟩,
   Matrix.of fun i j => red_OE ⟨g.inv i j, hlei i j⟩,
   by apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
      have h1 : (∑ l, red_OE ⟨g.val i l, hle i l⟩ * red_OE ⟨g.inv l j, hlei l j⟩) =
          red_OE ⟨∑ l, g.val i l * g.inv l j, hsum g.val g.inv hle hlei i j Finset.univ⟩ := by
        have hsub : (⟨∑ l, g.val i l * g.inv l j, hsum g.val g.inv hle hlei i j Finset.univ⟩ : v.valuationSubring) =
            ∑ l, ⟨g.val i l, hle i l⟩ * ⟨g.inv l j, hlei l j⟩ := Subtype.ext (by push_cast; rfl)
        rw [hsub, map_sum]; exact Finset.sum_congr rfl fun l _ => (map_mul red_OE _ _).symm
      rw [h1]
      have h2 : ∑ l, g.val i l * g.inv l j = (1 : Matrix (Fin m) (Fin m) E) i j := by
        rw [← Matrix.mul_apply, g.val_inv]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq]
        exact (congrArg red_OE (Subtype.ext (by simpa using h2) :
          (⟨∑ l, g.val i l * g.inv l i, _⟩ : v.valuationSubring) = 1)).trans (map_one red_OE)
      · rw [Matrix.one_apply_ne hij]
        exact (congrArg red_OE (Subtype.ext (by simpa [hij] using h2) :
          (⟨∑ l, g.val i l * g.inv l j, _⟩ : v.valuationSubring) = 0)).trans (map_zero red_OE),
   by apply Matrix.ext; intro i j; rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
      have h1 : (∑ l, red_OE ⟨g.inv i l, hlei i l⟩ * red_OE ⟨g.val l j, hle l j⟩) =
          red_OE ⟨∑ l, g.inv i l * g.val l j, hsum g.inv g.val hlei hle i j Finset.univ⟩ := by
        have hsub : (⟨∑ l, g.inv i l * g.val l j, hsum g.inv g.val hlei hle i j Finset.univ⟩ : v.valuationSubring) =
            ∑ l, ⟨g.inv i l, hlei i l⟩ * ⟨g.val l j, hle l j⟩ := Subtype.ext (by push_cast; rfl)
        rw [hsub, map_sum]; exact Finset.sum_congr rfl fun l _ => (map_mul red_OE _ _).symm
      rw [h1]
      have h2 : ∑ l, g.inv i l * g.val l j = (1 : Matrix (Fin m) (Fin m) E) i j := by
        rw [← Matrix.mul_apply, g.inv_val]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq]
        exact (congrArg red_OE (Subtype.ext (by simpa using h2) :
          (⟨∑ l, g.inv i l * g.val l i, _⟩ : v.valuationSubring) = 1)).trans (map_one red_OE)
      · rw [Matrix.one_apply_ne hij]
        exact (congrArg red_OE (Subtype.ext (by simpa [hij] using h2) :
          (⟨∑ l, g.inv i l * g.val l j, _⟩ : v.valuationSubring) = 0)).trans (map_zero red_OE)⟩

/-- Given a scaled polynomial unit `(p, pv, pi)` over `OE` representing a `RootMap` `u`,
match its reduction mod `m_OE` with `u_R` via `PinRigidity.Ray`. -/
lemma match_ray_to_oe_of_scaled
    {E Γ₀ k : Type} [Field E] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀]
    [Field k] [IsAlgClosed k] {m r₂ : ℕ}
    (v : Valuation E Γ₀) (red_OE : v.valuationSubring →+* k)
    (hred_ker : ∀ x : v.valuationSubring, red_OE x = 0 ↔ v x.val < 1)
    (hred_surj : Function.Surjective red_OE)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hred_R2 : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂' →
      (hle : ∀ i j, v (g.val i j) ≤ 1) → (hlei : ∀ i j, v (g.inv i j) ≤ 1) →
      matRedOE v red_OE g hle hlei ∈ R₂)
    (α β' : Fin r₂ → ℤ) (hα : α ≠ 0) (hpair' : PinCheck.dot α β' = 2)
    {T_k : TorusChart r₂ R₂} (ht_k : ∀ t, (T_k.t t).val = torUnit w₂ t)
    {u : E → G₂'} (hu : ∀ x : E, u x ∈ Set.univ)
    {u_R : k → R₂} (hu_R : RootMap T_k R₂ α (fun x => (u_R x).val))
    (hray_R : PinRigidity.Ray (PinRigidity.TSet R₂ w₂) u_R)
    (p : (Matrix (Fin m) (Fin m) (Polynomial E))ˣ)
    (hp_ev : ∀ x : E, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p = (u x).val)
    (hp0 : p.val.map (Polynomial.eval 0) = 1)
    (hv_wt : ∀ i j d, (p.val i j).coeff d ≠ 0 →
      w₂ i - w₂ j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (p.val i j).coeff 0 = 1))
    (a₀ : Eˣ) {i₀ j₀ : Fin m} {d₀ : ℕ} (hd₀ : 0 < d₀)
    (hval_eq : v ((p.val i₀ j₀).coeff d₀ * (a₀ : E) ^ d₀) = 1)
    (hv_le : ∀ i j d, v ((p.val i j).coeff d * (a₀ : E) ^ d) ≤ 1)
    (hi_le : ∀ i j d, v ((p.inv i j).coeff d * (a₀ : E) ^ d) ≤ 1) :
    let pv : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
      Matrix.of fun i j => ∑ d ∈ (p.val i j).support,
        Polynomial.monomial d ⟨(p.val i j).coeff d * (a₀ : E) ^ d, hv_le i j d⟩
    ∃ lam : kˣ,
      (∀ x : v.valuationSubring, ∀ i j,
        red_OE (Polynomial.eval x (pv i j)) = (u_R ((lam : k) * red_OE x)).val.val i j) ∧
      (∀ x : v.valuationSubring, ∀ (hle : ∀ i j, v ((u ((a₀ : E) * x.val)).val.val i j) ≤ 1)
        (hlei : ∀ i j, v ((u ((a₀ : E) * x.val)).val.inv i j) ≤ 1),
        ∀ i j, red_OE ⟨(u ((a₀ : E) * x.val)).val.val i j, hle i j⟩ =
          (u_R ((lam : k) * red_OE x)).val.val i j) ∧
      (∀ x : v.valuationSubring, ∀ i j, v ((u ((a₀ : E) * x.val)).val.val i j) ≤ 1) ∧
      (∀ x : v.valuationSubring, ∀ i j, v ((u ((a₀ : E) * x.val)).val.inv i j) ≤ 1) ∧
      (∀ x : k, ∀ i j, (u_R x).val.val i j ≠ 0 →
        ∃ d : ℕ, w₂ i - w₂ j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (u_R x).val.val i j = 1)) ∧
      (∀ x : k, ∀ i, (u_R x).val.val i i = 1) := by
  classical
  have _ := hu
  intro pv
  let pi : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
    Matrix.of fun i j => ∑ d ∈ (p.inv i j).support,
      Polynomial.monomial d ⟨(p.inv i j).coeff d * (a₀ : E) ^ d, hi_le i j d⟩
  have hval_sum_le : ∀ {ι : Type} (s : Finset ι) (f : ι → E),
      (∀ i ∈ s, v (f i) ≤ 1) → v (∑ i ∈ s, f i) ≤ 1 := fun s f hf => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (v.map_add_le_max' _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  have hev_eq : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E))
      (hM : ∀ i j d, v ((M i j).coeff d * (a₀ : E) ^ d) ≤ 1) (x : E),
      ((Matrix.of fun i j => ∑ d ∈ (M i j).support,
        Polynomial.monomial d ⟨(M i j).coeff d * (a₀ : E) ^ d, hM i j d⟩).map
          (Polynomial.mapRingHom v.valuationSubring.subtype)).map (Polynomial.eval x) =
      M.map (Polynomial.eval ((a₀ : E) * x)) := fun M hM x => by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, Matrix.of_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
    change Polynomial.eval₂RingHom v.valuationSubring.subtype x
      (∑ d ∈ (M i j).support, Polynomial.monomial d ⟨(M i j).coeff d * (a₀ : E) ^ d, hM i j d⟩) = _
    rw [map_sum, Polynomial.eval_eq_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    change (M i j).coeff d * (a₀ : E) ^ d * x ^ d = (M i j).coeff d * ((a₀ : E) * x) ^ d
    rw [mul_pow]; ring
  have hmul_pv : pv * pi = 1 := by
    apply Matrix.ext; intro i j; apply Polynomial.ext; intro d; apply Subtype.ext
    have heq_p : (pv.map (Polynomial.mapRingHom v.valuationSubring.subtype) *
        pi.map (Polynomial.mapRingHom v.valuationSubring.subtype)) i j =
        (1 : Matrix (Fin m) (Fin m) (Polynomial E)) i j :=
      Polynomial.funext fun x => by
        have hm : (pv.map (Polynomial.mapRingHom v.valuationSubring.subtype) *
            pi.map (Polynomial.mapRingHom v.valuationSubring.subtype)).map (Polynomial.eval x) = 1 := by
          have h1 : (pv.map (Polynomial.mapRingHom v.valuationSubring.subtype) *
              pi.map (Polynomial.mapRingHom v.valuationSubring.subtype)).map (Polynomial.eval x) =
              (pv.map (Polynomial.mapRingHom v.valuationSubring.subtype)).map (Polynomial.eval x) *
              (pi.map (Polynomial.mapRingHom v.valuationSubring.subtype)).map (Polynomial.eval x) :=
            (Polynomial.evalRingHom x).mapMatrix.map_mul _ _
          rw [h1, hev_eq p.val hv_le x, hev_eq p.inv hi_le x]
          have h2 : p.val.map (Polynomial.eval ((a₀ : E) * x)) * p.inv.map (Polynomial.eval ((a₀ : E) * x)) =
              (p.val * p.inv).map (Polynomial.eval ((a₀ : E) * x)) :=
            ((Polynomial.evalRingHom ((a₀ : E) * x)).mapMatrix.map_mul p.val p.inv).symm
          rw [h2, p.val_inv]
          exact (Polynomial.evalRingHom ((a₀ : E) * x)).mapMatrix.map_one
        have hc := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hm
        by_cases h : i = j
        · subst h; simpa [Matrix.map_apply, Polynomial.eval_one] using hc
        · simpa [Matrix.map_apply, Matrix.one_apply_ne h] using hc
    have hc := congrArg (fun q : Polynomial E => q.coeff d) heq_p
    have hL : ((pv * pi).map (Polynomial.mapRingHom v.valuationSubring.subtype)) i j =
        (pv.map (Polynomial.mapRingHom v.valuationSubring.subtype) *
          pi.map (Polynomial.mapRingHom v.valuationSubring.subtype)) i j :=
      congrArg (fun M => M i j) ((Polynomial.mapRingHom v.valuationSubring.subtype).mapMatrix.map_mul pv pi)
    rw [← hL] at hc
    by_cases hij : i = j
    · subst hij
      have := hc; simp only [Matrix.map_apply, Polynomial.coeff_map, Matrix.one_apply_eq,
        Polynomial.coeff_one] at this
      by_cases hd0 : d = 0
      · subst hd0; simpa [Matrix.one_apply_eq, Polynomial.coeff_one] using this
      · simpa [Matrix.one_apply_eq, Polynomial.coeff_one, hd0] using this
    · simpa [Matrix.map_apply, Polynomial.coeff_map, Matrix.one_apply_ne hij] using hc
  let p_bar : (Matrix (Fin m) (Fin m) (Polynomial k))ˣ :=
    ⟨pv.map (Polynomial.mapRingHom red_OE), pi.map (Polynomial.mapRingHom red_OE),
     by have h1 := congrArg (fun M => M.map (Polynomial.mapRingHom red_OE)) hmul_pv
        have h2 : (pv * pi).map (Polynomial.mapRingHom red_OE) =
            pv.map (Polynomial.mapRingHom red_OE) * pi.map (Polynomial.mapRingHom red_OE) :=
          (Polynomial.mapRingHom red_OE).mapMatrix.map_mul pv pi
        rw [h2] at h1
        exact h1.trans (Polynomial.mapRingHom red_OE).mapMatrix.map_one,
     by have h1 := congrArg (fun M => M.map (Polynomial.mapRingHom red_OE)) (mul_eq_one_comm.mp hmul_pv)
        have h2 : (pi * pv).map (Polynomial.mapRingHom red_OE) =
            pi.map (Polynomial.mapRingHom red_OE) * pv.map (Polynomial.mapRingHom red_OE) :=
          (Polynomial.mapRingHom red_OE).mapMatrix.map_mul pi pv
        rw [h2] at h1
        exact h1.trans (Polynomial.mapRingHom red_OE).mapMatrix.map_one⟩
  have hle_all : ∀ x : v.valuationSubring, ∀ i j, v ((u ((a₀ : E) * x.val)).val.val i j) ≤ 1 := fun x i j => by
    have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (congrArg Units.val (hp_ev ((a₀ : E) * x.val)))
    rw [← this]; change v (Polynomial.eval ((a₀ : E) * x.val) (p.val i j)) ≤ 1
    rw [Polynomial.eval_eq_sum]
    refine hval_sum_le _ _ fun d _ => ?_
    calc v ((p.val i j).coeff d * ((a₀ : E) * x.val) ^ d)
        = v ((p.val i j).coeff d * (a₀ : E) ^ d) * v x.val ^ d := by
          rw [mul_pow, ← mul_assoc, map_mul, map_pow]
      _ ≤ 1 * 1 ^ d := mul_le_mul' (hv_le i j d) ((pow_le_one₀ (zero_le') x.2).trans_eq (one_pow d).symm)
      _ = 1 := by simp
  have hlei_all : ∀ x : v.valuationSubring, ∀ i j, v ((u ((a₀ : E) * x.val)).val.inv i j) ≤ 1 := fun x i j => by
    have := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (congrArg Units.inv (hp_ev ((a₀ : E) * x.val)))
    rw [← this]; change v (Polynomial.eval ((a₀ : E) * x.val) (p.inv i j)) ≤ 1
    rw [Polynomial.eval_eq_sum]
    refine hval_sum_le _ _ fun d _ => ?_
    calc v ((p.inv i j).coeff d * ((a₀ : E) * x.val) ^ d)
        = v ((p.inv i j).coeff d * (a₀ : E) ^ d) * v x.val ^ d := by
          rw [mul_pow, ← mul_assoc, map_mul, map_pow]
      _ ≤ 1 * 1 ^ d := mul_le_mul' (hi_le i j d) ((pow_le_one₀ (zero_le') x.2).trans_eq (one_pow d).symm)
      _ = 1 := by simp
  have hpv_val : ∀ x : v.valuationSubring, ∀ i j,
      (Polynomial.eval x (pv i j)).val = (u ((a₀ : E) * x.val)).val.val i j := fun x i j => by
    have hR := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (congrArg Units.val (hp_ev ((a₀ : E) * x.val)))
    rw [← hR]; change _ = Polynomial.eval _ (p.val i j)
    rw [Polynomial.eval_eq_sum]
    have hL : (Polynomial.eval x (pv i j)).val =
        ∑ d ∈ (p.val i j).support, (p.val i j).coeff d * (a₀ : E) ^ d * x.val ^ d := by
      change v.valuationSubring.subtype (Polynomial.evalRingHom x
        (∑ d ∈ (p.val i j).support, Polynomial.monomial d ⟨(p.val i j).coeff d * (a₀ : E) ^ d, hv_le i j d⟩)) = _
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun d _ => by
        simp [Polynomial.eval_monomial, map_mul, map_pow]
    change (Polynomial.eval x (pv i j)).val = _
    rw [hL]
    change _ = (p.val i j).sum fun e a => a * ((a₀ : E) * x.val) ^ e
    rw [Polynomial.sum_def]
    exact Finset.sum_congr rfl fun d _ => by rw [mul_pow]; ring
  have hred_eq_bar : ∀ x : v.valuationSubring, ∀ i j,
      red_OE (Polynomial.eval x (pv i j)) = Polynomial.eval (red_OE x) (p_bar.val i j) := fun x i j => by
    change _ = Polynomial.eval (red_OE x) (Polynomial.map red_OE (pv i j))
    rw [Polynomial.eval_map]
    have h := Polynomial.hom_eval₂ (pv i j) (RingHom.id v.valuationSubring) red_OE x
    rw [RingHom.comp_id] at h; exact h
  let u_bar : k → R₂ := fun y =>
    ⟨Units.map ((Polynomial.evalRingHom y).mapMatrix.toMonoidHom) p_bar, by
      obtain ⟨x, rfl⟩ := hred_surj y
      have hmem := hred_R2 (u ((a₀ : E) * x.val)).val (u ((a₀ : E) * x.val)).2 (hle_all x) (hlei_all x)
      have heq_g : Units.map ((Polynomial.evalRingHom (red_OE x)).mapMatrix.toMonoidHom) p_bar =
          matRedOE v red_OE (u ((a₀ : E) * x.val)).val (hle_all x) (hlei_all x) :=
        Units.ext (Matrix.ext fun i j => by
          change Polynomial.eval (red_OE x) (p_bar.val i j) =
            red_OE ⟨(u ((a₀ : E) * x.val)).val.val i j, hle_all x i j⟩
          rw [← hred_eq_bar x i j]
          exact congrArg red_OE (Subtype.ext (hpv_val x i j)))
      rwa [heq_g]⟩
  have hbar_0 : u_bar 0 = 1 := Subtype.ext (Units.ext (Matrix.ext fun i j => by
    change Polynomial.eval (0 : k) (Polynomial.map red_OE (pv i j)) = (1 : Matrix (Fin m) (Fin m) k) i j
    rw [show (0 : k) = red_OE 0 from (map_zero red_OE).symm, Polynomial.eval_map]
    change Polynomial.eval₂RingHom red_OE (red_OE 0)
      (∑ d ∈ (p.val i j).support, Polynomial.monomial d ⟨(p.val i j).coeff d * (a₀ : E) ^ d, hv_le i j d⟩) = _
    rw [map_sum]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    by_cases h0s : 0 ∈ (p.val i j).support
    · rw [Finset.sum_eq_single 0 (fun d _ hd => by simp [hd, map_zero]) (fun hm => (hm h0s).elim)]
      obtain ⟨hij, hval⟩ := (hv_wt i j 0 (Polynomial.mem_support_iff.mp h0s)).2 rfl
      subst hij
      have h1 : (⟨(p.val i i).coeff 0 * (a₀ : E) ^ 0, hv_le i i 0⟩ : v.valuationSubring) = 1 :=
        Subtype.ext (by simp [hval])
      rw [h1, map_one, pow_zero, mul_one, Matrix.one_apply_eq]
    · rw [Finset.sum_eq_zero fun d hd => by simp [show d ≠ 0 from fun h => h0s (h ▸ hd)]]
      have hc0 : (p.val i j).coeff 0 = 0 := Polynomial.notMem_support_iff.mp h0s
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hp0
      simp only [Matrix.map_apply, ← Polynomial.coeff_zero_eq_eval_zero, hc0] at h
      by_cases hij : i = j
      · subst hij; simp only [Matrix.one_apply_eq] at h; exact (zero_ne_one h).elim
      · rw [Matrix.one_apply_ne hij]))
  have hbar_poly : ∃ P, PinRigidity.Along u_bar P :=
    ⟨fun z : Bool × Fin m × Fin m =>
        (MvPolynomial.uniqueAlgEquiv k Unit).symm (if z.1 then p_bar.val z.2.1 z.2.2 else p_bar.inv z.2.1 z.2.2),
      fun s (z : Bool × Fin m × Fin m) => by
        have hev1 := PinLines.onevar_eval
          ((MvPolynomial.uniqueAlgEquiv k Unit).symm (if z.1 then p_bar.val z.2.1 z.2.2 else p_bar.inv z.2.1 z.2.2)) s
        rw [AlgEquiv.apply_symm_apply] at hev1
        change MvPolynomial.eval s _ = _
        rw [← hev1]
        rcases z with ⟨bl, i, j⟩; cases bl <;> simp [Orbit4.point, u_bar, Polynomial.aeval_def]⟩
  have hbar_scale : ∀ g ∈ PinRigidity.TSet R₂ w₂, ∀ y,
      PinRigidity.Scales u_R g y → PinRigidity.Scales u_bar g y := by
    intro g ⟨s, hs⟩ y hsy x
    have hchi : ((PinMatrix.ev s α : kˣ) : k) = y := by
      have h1 := congrArg Subtype.val (hsy 1)
      have h2 := hu_R.2.2.2.2.2.2 s 1
      rw [show T_k.t s = g.val from Units.ext ((ht_k s).trans hs.symm)] at h2
      have h1' : g.val * (u_R 1).val = (u_R y).val * g.val := by simpa [mul_one] using h1
      have h2' : g.val * (u_R 1).val * g.val⁻¹ = (u_R (PinMatrix.ev s α)).val := by
        simpa [mul_one, show wtEval α s = PinMatrix.ev s α from rfl] using h2
      have : u_R y = u_R (PinMatrix.ev s α) := Subtype.ext (by
        rw [← h2']; exact eq_mul_inv_of_mul_eq h1'.symm)
      obtain ⟨q, hq⟩ := hu_R.2.2.2.2.2.1
      have h01 : y = PinMatrix.ev s α := (hq y).symm.trans (by
        have heq := congrArg (fun g : R₂ => MvPolynomial.eval (fun b => g.val.val b.1 b.2) q) this
        exact heq.trans (hq _))
      exact h01.symm
    apply Subtype.ext; apply Units.ext; apply Matrix.ext; intro i j
    have hcalc : ((torUnit w₂ s).val * (u_bar x).val.val) i j = ((u_bar (y * x)).val.val * (torUnit w₂ s).val) i j := by
      change (Matrix.diagonal (fun l => ((∏ a, s a ^ w₂ l a : kˣ) : k)) * (u_bar x).val.val) i j =
        ((u_bar (y * x)).val.val * Matrix.diagonal (fun l => ((∏ a, s a ^ w₂ l a : kˣ) : k))) i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      change ((∏ a, s a ^ w₂ i a : kˣ) : k) * Polynomial.eval x (Polynomial.map red_OE (pv i j)) =
        Polynomial.eval (y * x) (Polynomial.map red_OE (pv i j)) * ((∏ a, s a ^ w₂ j a : kˣ) : k)
      rw [Polynomial.eval_map, Polynomial.eval_map]
      change _ * Polynomial.eval₂RingHom red_OE x (∑ d ∈ (p.val i j).support, _) =
        Polynomial.eval₂RingHom red_OE (y * x) (∑ d ∈ (p.val i j).support, _) * _
      rw [map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hwt := (hv_wt i j d (Polynomial.mem_support_iff.mp hd)).1
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      have hchi_eq : ((∏ a, s a ^ w₂ i a : kˣ) : k) = y ^ d * ((∏ a, s a ^ w₂ j a : kˣ) : k) := by
        rw [← hchi]
        have hi_p : ((∏ a, s a ^ w₂ i a : kˣ) : k) = ∏ a, (s a : k) ^ w₂ i a := by
          change (Units.coeHom k) (∏ a, s a ^ w₂ i a) = _
          rw [map_prod]; exact Finset.prod_congr rfl fun a _ => Units.val_zpow_eq_zpow_val _ _
        have hj_p : ((∏ a, s a ^ w₂ j a : kˣ) : k) = ∏ a, (s a : k) ^ w₂ j a := by
          change (Units.coeHom k) (∏ a, s a ^ w₂ j a) = _
          rw [map_prod]; exact Finset.prod_congr rfl fun a _ => Units.val_zpow_eq_zpow_val _ _
        have hev_p : ((PinMatrix.ev s α : kˣ) : k) = ∏ a, (s a : k) ^ α a := by
          change (Units.coeHom k) (∏ a, s a ^ α a) = _
          rw [map_prod]; exact Finset.prod_congr rfl fun a _ => Units.val_zpow_eq_zpow_val _ _
        rw [hi_p, hj_p, hev_p]
        have : (∏ a, (s a : k) ^ w₂ i a) / (∏ a, (s a : k) ^ w₂ j a) = (∏ a, (s a : k) ^ α a) ^ d := by
          rw [← Finset.prod_div_distrib, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [← zpow_sub₀ (s a).ne_zero, ← zpow_natCast, ← zpow_mul]
          exact congrArg ((s a : k) ^ ·) (by simpa [mul_comm] using congrFun hwt a)
        exact (div_eq_iff (Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (s a).ne_zero)).mp this
      rw [mul_pow, hchi_eq]; ring
    change (g.val.val * (u_bar x).val.val) i j = ((u_bar (y * x)).val.val * g.val.val) i j
    rw [hs]; exact hcalc
  obtain ⟨lam_k, hlam_eq⟩ := hray_R.full u_bar hbar_0 hbar_poly hbar_scale
  have hbar_eq_all : ∀ x : k, u_bar x = u_R (lam_k * x) := fun x => by
    by_cases hx : x = 0
    · rw [hx, mul_zero, hbar_0, hray_R.zero]
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
      have hz0 : z ≠ 0 := fun h0 => hx (by rw [← hz, h0]; simp)
      let s : Fin r₂ → kˣ := coEval β' (Units.mk0 z hz0)
      have hxs : ((PinMatrix.ev s α : kˣ) : k) = x := by
        have hpz : ∀ (u : Finset (Fin r₂)), ∏ a ∈ u, z ^ (β' a * α a) = z ^ (∑ a ∈ u, β' a * α a) := fun u => by
          induction u using Finset.induction_on with
          | empty => simp
          | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hz0, ih]
        have : (∏ a : Fin r₂, (s a : k) ^ α a) = z ^ PinCheck.dot α β' := by
          simp only [s, coEval, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_mul, hpz Finset.univ]
          congr 1; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        have hev_p : ((PinMatrix.ev s α : kˣ) : k) = ∏ a : Fin r₂, (s a : k) ^ α a := by
          change (Units.coeHom k) (∏ a, s a ^ α a) = _
          rw [map_prod]; exact Finset.prod_congr rfl fun a _ => Units.val_zpow_eq_zpow_val _ _
        rw [hev_p, this, hpair', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hz]
      have hs_g : PinLines.diag T_k s ∈ PinRigidity.TSet R₂ w₂ := ⟨s, ht_k s⟩
      have hsc_s : ∀ y : k, PinLines.diag T_k s * u_R y = u_R (x * y) * PinLines.diag T_k s := fun y =>
        Subtype.ext (by
          have hwt : ((wtEval α s : kˣ) : k) = x := hxs
          have hr := hu_R.2.2.2.2.2.2 s y
          rw [hwt] at hr
          exact mul_inv_eq_iff_eq_mul.mp hr)
      have h1 := hbar_scale _ hs_g x hsc_s 1
      have h2 := hsc_s lam_k
      rw [mul_one, hlam_eq] at h1
      have h1' : u_bar x = PinLines.diag T_k s * u_R lam_k * (PinLines.diag T_k s)⁻¹ :=
        eq_mul_inv_of_mul_eq h1.symm
      rw [h1', mul_comm lam_k x]
      exact mul_inv_eq_iff_eq_mul.mpr h2
  have hlam_ne : lam_k ≠ 0 := fun h0 => by
    have hc0 : (p_bar.val i₀ j₀).coeff d₀ = 0 := by
      have hp_c : p_bar.val i₀ j₀ = Polynomial.C ((p_bar.val i₀ j₀).coeff 0) :=
        Polynomial.funext fun x => by
          have h1 := congrArg (fun g : R₂ => g.val.val i₀ j₀) (hbar_eq_all x)
          have h2 := congrArg (fun g : R₂ => g.val.val i₀ j₀) (hbar_eq_all 0)
          rw [h0, zero_mul] at h1 h2
          simpa [u_bar, Polynomial.coeff_zero_eq_eval_zero] using h1.trans h2.symm
      rw [hp_c, Polynomial.coeff_C, ite_eq_right hd₀.ne']
    have hnz : (p_bar.val i₀ j₀).coeff d₀ ≠ 0 := by
      have hmem_s : d₀ ∈ (p.val i₀ j₀).support := Polynomial.mem_support_iff.mpr fun hc => by
        rw [hc, zero_mul, map_zero] at hval_eq; exact zero_ne_one hval_eq
      change ((pv i₀ j₀).map red_OE).coeff d₀ ≠ 0
      have hsum_coeff : ∀ (u : Finset ℕ) (f : ℕ → Polynomial v.valuationSubring),
          (∑ d ∈ u, f d).coeff d₀ = ∑ d ∈ u, (f d).coeff d₀ := fun u f => by
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
      rw [Polynomial.coeff_map, show pv i₀ j₀ = ∑ d ∈ (p.val i₀ j₀).support,
        Polynomial.monomial d ⟨(p.val i₀ j₀).coeff d * (a₀ : E) ^ d, hv_le i₀ j₀ d⟩ from rfl,
        hsum_coeff, Finset.sum_eq_single d₀
        (fun d _ hne => by simp [Polynomial.coeff_monomial, hne]) (fun hm => (hm hmem_s).elim)]
      simp only [Polynomial.coeff_monomial, ite_true, Finsupp.single_eq_same]
      intro h0''
      have hlt1 : v ((p.val i₀ j₀).coeff d₀ * (a₀ : E) ^ d₀) < 1 := (hred_ker _).mp h0''
      exact lt_irrefl 1 (by simpa [hval_eq] using hlt1)
    exact hnz hc0
  obtain ⟨p_R, hpR_ev, hpR_wt⟩ := rootMap_poly_equivariant ht_k hu_R
  have hR_0 : p_R.val.map (Polynomial.eval 0) = 1 := by
    simpa using congrArg Units.val ((hpR_ev 0).trans hu_R.2.1)
  have hR_wt : ∀ i j d, (p_R.val i j).coeff d ≠ 0 →
      w₂ i - w₂ j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (p_R.val i j).coeff 0 = 1) := by
    intro i j d hne
    have hpR_ne : ∃ x : k, p_R.val.map (Polynomial.eval x) ≠ 1 :=
      ⟨1, fun h1 => by
        obtain ⟨q, hq⟩ := hu_R.2.2.2.2.2.1
        have h01 : (1 : k) = 0 := (hq 1).symm.trans (by
          have h1' : (fun b : Fin m × Fin m => ((u_R 1).val).val b.1 b.2) =
              fun b => ((u_R 0).val).val b.1 b.2 := by
            rw [show ((u_R 1).val).val = 1 from (congrArg Units.val (hpR_ev 1)).symm.trans h1,
              show ((u_R 0).val).val = 1 from congrArg Units.val hu_R.2.1]
          simpa [h1'] using hq 0)
        exact one_ne_zero h01⟩
    exact (scale_poly_unit_to_oe (1 : Valuation k (WithZero (Multiplicative ℤ))) w₂ α hα p_R hR_0 hpR_ne hpR_wt).1 i j d hne
  refine ⟨Units.mk0 lam_k hlam_ne, fun x i j => ?_, fun x hle hlei i j => ?_, hle_all, hlei_all, ?_, ?_⟩
  · exact (hred_eq_bar x i j).trans (congrArg (fun g : R₂ => g.val.val i j) (hbar_eq_all (red_OE x)))
  · have h1 := (hred_eq_bar x i j).trans (congrArg (fun g : R₂ => g.val.val i j) (hbar_eq_all (red_OE x)))
    exact (congrArg red_OE (Subtype.ext (hpv_val x i j).symm)).trans h1
  · intro x i j hne
    have := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) (congrArg Units.val (hpR_ev x))
    rw [← this] at hne; change Polynomial.eval x (p_R.val i j) ≠ 0 at hne
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at hne
    obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hwt, hd0⟩ := hR_wt i j d (left_ne_zero_of_mul hcd)
    refine ⟨d, hwt, fun h => ?_⟩
    subst h
    have h0 := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) (congrArg Units.val (hpR_ev x))
    have hij := (hd0 rfl).1
    refine ⟨hij, ?_⟩
    rw [← h0]; change Polynomial.eval x (p_R.val i j) = 1
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_eq_single 0]
    · simpa using (hd0 rfl).2
    · intro e he he0
      have hew := (hR_wt i j e (Polynomial.mem_support_iff.mp he)).1
      rw [hij, sub_self] at hew
      exact absurd ((smul_eq_zero.mp hew.symm).resolve_right hα) (by omega)
    · intro hm; exact (hm hd).elim
  · intro x i
    have h0 := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i i) (congrArg Units.val (hpR_ev x))
    rw [← h0]; change Polynomial.eval x (p_R.val i i) = 1
    have hsup : ∀ e ∈ (p_R.val i i).support, e = 0 := fun e he => by
      have hew := (hR_wt i i e (Polynomial.mem_support_iff.mp he)).1
      rw [sub_self] at hew
      have := (smul_eq_zero.mp hew.symm).resolve_right hα; omega
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    by_cases h0s : 0 ∈ (p_R.val i i).support
    · rw [Finset.sum_eq_single 0 (fun e he he0 => (he0 (hsup e he)).elim) (fun hm => (hm h0s).elim)]
      simpa using (hR_wt i i 0 (Polynomial.mem_support_iff.mp h0s)).2 rfl |>.2
    · have h := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i i) hR_0
      simp only [Matrix.map_apply, Matrix.one_apply_eq, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.notMem_support_iff.mp h0s] at h
      exact (zero_ne_one h).elim

private lemma coroot_eq_of_torUnit_eq {k : Type} [Field k] [Infinite k] {m r₂ : ℕ}
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hspan_w₂ : ∀ y : Fin r₂ → ℤ, ∃ c : Fin m → ℤ, ∀ a : Fin r₂, y a = ∑ i : Fin m, c i * w₂ i a)
    (β β' : Fin r₂ → ℤ)
    (hco_eq : ∀ zk : kˣ, torUnit w₂ (coEval β zk) = torUnit w₂ (coEval β' zk)) :
    β = β' := by
  classical
  have hpz : ∀ {ι : Type} [DecidableEq ι] (zk : kˣ) (f : ι → ℤ) (u : Finset ι),
      ∏ b ∈ u, zk ^ f b = zk ^ (∑ b ∈ u, f b) :=
    fun zk f u => by
      induction u using Finset.induction_on with
      | empty => simp
      | insert b u hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, zpow_add, ih]
  funext a
  obtain ⟨e, he⟩ := hspan_w₂ (Pi.single a 1)
  have hpow : ∀ zk : kˣ, zk ^ β a = zk ^ β' a := fun zk => by
    have h := hco_eq zk
    have hprod : ∀ i : Fin m, zk ^ (∑ b, w₂ i b * β b) = zk ^ (∑ b, w₂ i b * β' b) := fun i => by
      have hi := congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.val i i) h
      have hL1 : (torUnit w₂ (coEval β zk)).val i i = (zk ^ (∑ b, w₂ i b * β b) : kˣ) := by
        simp only [torUnit, diagUnit, coEval, Matrix.diagonal_apply_eq]
        congr 1
        have : (∏ b : Fin r₂, (zk ^ β b) ^ w₂ i b) = ∏ b : Fin r₂, zk ^ (w₂ i b * β b) :=
          Finset.prod_congr rfl fun b _ => by rw [← zpow_mul, mul_comm]
        rw [this, hpz]
      have hR1 : (torUnit w₂ (coEval β' zk)).val i i = (zk ^ (∑ b, w₂ i b * β' b) : kˣ) := by
        simp only [torUnit, diagUnit, coEval, Matrix.diagonal_apply_eq]
        congr 1
        have : (∏ b : Fin r₂, (zk ^ β' b) ^ w₂ i b) = ∏ b : Fin r₂, zk ^ (w₂ i b * β' b) :=
          Finset.prod_congr rfl fun b _ => by rw [← zpow_mul, mul_comm]
        rw [this, hpz]
      exact Units.ext (hL1.symm.trans (hi.trans hR1))
    have hL : ∏ i : Fin m, (zk ^ (∑ b, w₂ i b * β b)) ^ e i = zk ^ β a := by
      have : (∏ i : Fin m, (zk ^ (∑ b, w₂ i b * β b)) ^ e i) =
          ∏ i : Fin m, zk ^ ((∑ b, w₂ i b * β b) * e i) :=
        Finset.prod_congr rfl fun i _ => (zpow_mul _ _ _).symm
      rw [this, hpz]; congr 1
      calc ∑ i, (∑ b, w₂ i b * β b) * e i
          = ∑ b, (∑ i, e i * w₂ i b) * β b := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ b, (Pi.single (M := fun _ => ℤ) a 1 b) * β b :=
            Finset.sum_congr rfl fun b _ => by rw [← he b]
        _ = β a := by simp [Pi.single_apply]
    have hR : ∏ i : Fin m, (zk ^ (∑ b, w₂ i b * β' b)) ^ e i = zk ^ β' a := by
      have : (∏ i : Fin m, (zk ^ (∑ b, w₂ i b * β' b)) ^ e i) =
          ∏ i : Fin m, zk ^ ((∑ b, w₂ i b * β' b) * e i) :=
        Finset.prod_congr rfl fun i _ => (zpow_mul _ _ _).symm
      rw [this, hpz]; congr 1
      calc ∑ i, (∑ b, w₂ i b * β' b) * e i
          = ∑ b, (∑ i, e i * w₂ i b) * β' b := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ b, (Pi.single (M := fun _ => ℤ) a 1 b) * β' b :=
            Finset.sum_congr rfl fun b _ => by rw [← he b]
        _ = β' a := by simp [Pi.single_apply]
    rw [← hL, ← hR]; exact Finset.prod_congr rfl fun i _ => by rw [hprod i]
  by_contra hne
  let kn : ℕ := (β a - β' a).natAbs
  have hk_pos : 0 < kn := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hPne : (Polynomial.X ^ kn - 1 : Polynomial k) ≠ 0 := fun h0 => by
    have := congrArg (fun f : Polynomial k => f.coeff kn) h0
    simp [Polynomial.coeff_X_pow_self, Polynomial.coeff_one, hk_pos.ne'] at this
  have hinf : Set.Infinite {x : k | x ≠ 0} := by
    convert (Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0) using 1
    ext x; simp
  obtain ⟨x, hx0, hxnot⟩ := hinf.exists_notMem_finset (Polynomial.X ^ kn - 1 : Polynomial k).roots.toFinset
  have h1 : (Units.mk0 x hx0) ^ (β a - β' a) = 1 := by
    rw [zpow_sub, mul_inv_eq_one]; exact hpow _
  have hxk : x ^ kn = 1 := by
    have h1' := congrArg Units.val h1
    rcases Int.natAbs_eq (β a - β' a) with he | he
    · rw [he, zpow_natCast] at h1'; exact h1'
    · rw [he, zpow_neg, zpow_natCast] at h1
      have hval := congrArg Units.val (inv_eq_one.mp h1)
      rw [Units.val_pow_eq_pow_val] at hval; exact hval
  exact hxnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr
    (by simp [Polynomial.IsRoot.def, hxk])))

/-- Given `D₂.image Prod.fst = R₂_pairs.image Prod.fst` and the valuation-reduction property
`hred_R2`, prove **`D₂ = R₂_pairs`** in ALL characteristics including `p = 2`! -/
theorem same_root_datum_eq
    {E Γ₀ k : Type} [Field E] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀]
    [Field k] [IsAlgClosed k] {m r₂ : ℕ}
    (v : Valuation E Γ₀) (red_OE : v.valuationSubring →+* k)
    (hred_ker : ∀ x : v.valuationSubring, red_OE x = 0 ↔ v x.val < 1)
    (hred_surj : Function.Surjective red_OE)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hspan_w₂ : ∀ y : Fin r₂ → ℤ, ∃ c : Fin m → ℤ, ∀ a : Fin r₂, y a = ∑ i : Fin m, c i * w₂ i a)
    (D₂ R₂_pairs : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hD₂_data : RootS.Data D₂) (hR₂_data : RootS.Data R₂_pairs)
    (hM_G : PinBundle.Model G₂' w₂ D₂)
    (hM_R : PinBundle.Model R₂ w₂ R₂_pairs)
    (hroots_eq : D₂.image Prod.fst = R₂_pairs.image Prod.fst)
    (hred_R2 : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂' →
      (hle : ∀ i j, v (g.val i j) ≤ 1) → (hlei : ∀ i j, v (g.inv i j) ≤ 1) →
      matRedOE v red_OE g hle hlei ∈ R₂) :
    D₂ = R₂_pairs := by
  classical
  have hval_sum_le : ∀ {ι : Type} (s : Finset ι) (f : ι → E),
      (∀ i ∈ s, v (f i) ≤ 1) → v (∑ i ∈ s, f i) ≤ 1 := fun s f hf => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (v.map_add_le_max' _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  have hval_add_one : ∀ {x : E}, v x < 1 → v (1 + x) = 1 := fun {x} hx => by
    refine le_antisymm ((v.map_add_le_max' 1 x).trans (max_le (by simp) hx.le)) ?_
    by_contra hlt; push Not at hlt
    have h1 : v (1 : E) ≤ max (v (1 + x)) (v (-x)) := by
      simpa [add_neg_cancel_right] using v.map_add_le_max' (1 + x) (-x)
    rw [v.map_neg, map_one] at h1
    exact not_lt_of_ge h1 (max_lt hlt hx)
  -- Helper: rescale a `RootMap` `u` to `OE`, reduce mod `m_OE`, and match with `u_R` via `match_ray_to_oe_of_scaled`!
  have hmatch_ray : ∀ (α β' : Fin r₂ → ℤ) (hα : α ≠ 0) (hpair' : PinCheck.dot α β' = 2)
      {T_E : TorusChart r₂ G₂'} (ht_E : ∀ t, (T_E.t t).val = torUnit w₂ t)
      {T_k : TorusChart r₂ R₂} (ht_k : ∀ t, (T_k.t t).val = torUnit w₂ t)
      {u : E → G₂'} (hu : RootMap T_E G₂' α (fun x => (u x).val))
      {u_R : k → R₂} (hu_R : RootMap T_k R₂ α (fun x => (u_R x).val))
      (hray_R : PinRigidity.Ray (PinRigidity.TSet R₂ w₂) u_R),
      ∃ (a₀ : Eˣ) (lam : kˣ),
        (∀ x : v.valuationSubring, ∀ (hle : ∀ i j, v ((u ((a₀ : E) * x.val)).val.val i j) ≤ 1)
          (hlei : ∀ i j, v ((u ((a₀ : E) * x.val)).val.inv i j) ≤ 1),
          (∀ i j, red_OE ⟨(u ((a₀ : E) * x.val)).val.val i j, hle i j⟩ =
            (u_R ((lam : k) * red_OE x)).val.val i j)) ∧
        (∀ x : v.valuationSubring, ∀ i j, v ((u ((a₀ : E) * x.val)).val.val i j) ≤ 1) ∧
        (∀ x : v.valuationSubring, ∀ i j, v ((u ((a₀ : E) * x.val)).val.inv i j) ≤ 1) ∧
        (∀ x : k, ∀ i j, (u_R x).val.val i j ≠ 0 →
          ∃ d : ℕ, w₂ i - w₂ j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (u_R x).val.val i j = 1)) ∧
        (∀ x : k, ∀ i, (u_R x).val.val i i = 1) := by
    intro α β' hα hpair' T_E ht_E T_k ht_k u hu u_R hu_R hray_R
    obtain ⟨p, hp_ev, hp_wt⟩ := rootMap_poly_equivariant ht_E hu
    have hp_ne : ∃ x : E, p.val.map (Polynomial.eval x) ≠ 1 := by
      by_contra hall; push Not at hall
      have h1 : (u 1).val.val = 1 := (congrArg Units.val (hp_ev 1)).symm.trans (hall 1)
      obtain ⟨q, hq⟩ := hu.2.2.2.2.2.1
      have h01 : (1 : E) = 0 := (hq 1).symm.trans (by
        have h1' : (fun b : Fin m × Fin m => ((u 1).val).val b.1 b.2) = fun b => ((u 0).val).val b.1 b.2 := by
          rw [h1, show ((u 0).val).val = 1 from congrArg Units.val hu.2.1]
        simpa [h1'] using hq 0)
      exact one_ne_zero h01
    have hp0 : p.val.map (Polynomial.eval 0) = 1 := by
      simpa using congrArg Units.val ((hp_ev 0).trans hu.2.1)
    obtain ⟨hv_wt, -, a₀, i₀, j₀, d₀, hd₀, -, hval_eq, hv_le, hi_le⟩ :=
      scale_poly_unit_to_oe v w₂ α hα p hp0 hp_ne hp_wt
    obtain ⟨lam, -, hU_red, hle_all, hlei_all, hUR_wt, hUR_diag⟩ :=
      match_ray_to_oe_of_scaled v red_OE hred_ker hred_surj G₂' R₂ w₂ hred_R2
        α β' hα hpair' ht_k (fun _ => Set.mem_univ _) hu_R hray_R
        p hp_ev hp0 hv_wt a₀ hd₀ hval_eq hv_le hi_le
    exact ⟨a₀, lam, hU_red, hle_all, hlei_all, hUR_wt, hUR_diag⟩
  -- For every `(α, β) ∈ D₂`, find `β'` with `(α, β') ∈ R₂_pairs`, then prove `β = β'`!
  have hcoroot_eq : ∀ α β, (α, β) ∈ D₂ → (α, β) ∈ R₂_pairs := by
    intro α β hαβ
    have hα_R : α ∈ R₂_pairs.image Prod.fst := hroots_eq ▸ Finset.mem_image.mpr ⟨(α, β), hαβ, rfl⟩
    obtain ⟨⟨α', β'⟩, hαβ', rfl⟩ := Finset.mem_image.mp hα_R
    have hα_ne : α' ≠ 0 := ((hM_G.2.2.2.2.2.2 α' β).mp hαβ).1.1
    have hpair' : PinCheck.dot α' β' = 2 := ((hM_R.2.2.2.2.2.2 α' β').mp hαβ').2.1
    have hpair : PinCheck.dot α' β = 2 := ((hM_G.2.2.2.2.2.2 α' β).mp hαβ).2.1
    obtain ⟨T_E, ht_E⟩ := PinLines.torus hM_G
    obtain ⟨T_k, ht_k⟩ := PinLines.torus hM_R
    obtain ⟨_, uG, huG⟩ := ((hM_G.2.2.2.2.2.2 α' β).mp hαβ).1
    obtain ⟨_, uR, huR⟩ := ((hM_R.2.2.2.2.2.2 α' β').mp hαβ').1
    obtain ⟨U, V, hFP_G⟩ := PinFlag.model_pair hM_G ht_E hαβ huG
    obtain ⟨U_R, V_R, hFP_R⟩ := PinFlag.model_pair hM_R ht_k hαβ' huR
    obtain ⟨a₀, lam, hU_red, hU_le, hU_lei, hUR_wt, hUR_diag⟩ :=
      hmatch_ray α' β' hα_ne hpair' ht_E ht_k hFP_G.pos hFP_R.pos hFP_R.data.pos
    obtain ⟨b₀, mu, hV_red, hV_le, hV_lei, hVR_wt, _⟩ :=
      hmatch_ray (-α') (-β') (neg_ne_zero.mpr hα_ne)
        (by simpa [PinCheck.dot] using hpair') ht_E ht_k hFP_G.neg hFP_R.neg hFP_R.data.neg
    -- Build exchange law for `G₂'` and `R₂`!
    have hex_G : ∀ (s t : E) (z : Eˣ), z.val = 1 + s * t →
        (U s).val * (V t).val = (V (t / z.val)).val * torUnit w₂ (coEval β z) * (U (s / z.val)).val := by
      intro s t z hz
      have h := PinTurns.exchange
        (U := fun x => (U x).val) (V := fun x => (V x).val)
        ⟨hFP_G.pos.2.1, fun x y => (hFP_G.pos.2.2.1 x y).symm⟩
        ⟨hFP_G.neg.2.1, fun x y => (hFP_G.neg.2.2.1 x y).symm⟩
        (b := corootHom w₂ β)
        (fun z' x => by
          have h1 := hFP_G.pos.2.2.2.2.2.2 (coEval β z') x
          have hpz : ∀ (u : Finset (Fin r₂)), ∏ a ∈ u, z' ^ (β a * α' a) = z' ^ (∑ a ∈ u, β a * α' a) := fun u => by
            induction u using Finset.induction_on with
            | empty => simp
            | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
          have hwt : wtEval α' (coEval β z') = z' ^ 2 := by
            apply Units.ext
            change (∏ a, (z' ^ β a) ^ α' a : Eˣ).val = z'.val ^ 2
            simp_rw [← zpow_mul]; rw [hpz Finset.univ,
              show ∑ a, β a * α' a = PinCheck.dot α' β from Finset.sum_congr rfl fun a _ => mul_comm _ _,
              hpair, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; rfl
          rw [hwt, show T_E.t (coEval β z') = corootHom w₂ β z' from Units.ext (ht_E _)] at h1
          exact mul_inv_eq_iff_eq_mul.mp h1)
        (fun q r => by
          have h1 := congrArg Subtype.val (hFP_G.ratio q r)
          change PinTurns.turn (fun x => (U x).val) (fun x => (V x).val) q =
            T_E.t (coEval β (q / r)) * PinTurns.turn (fun x => (U x).val) (fun x => (V x).val) r at h1
          rwa [show T_E.t (coEval β (q / r)) = corootHom w₂ β (q / r) from Units.ext (ht_E _)] at h1) s t z hz
      exact h
    have hex_R : ∀ (s t : k) (z : kˣ), z.val = 1 + s * t →
        (U_R s).val * (V_R t).val = (V_R (t / z.val)).val * torUnit w₂ (coEval β' z) * (U_R (s / z.val)).val := by
      intro s t z hz
      have h := PinTurns.exchange
        (U := fun x => (U_R x).val) (V := fun x => (V_R x).val)
        ⟨hFP_R.pos.2.1, fun x y => (hFP_R.pos.2.2.1 x y).symm⟩
        ⟨hFP_R.neg.2.1, fun x y => (hFP_R.neg.2.2.1 x y).symm⟩
        (b := corootHom w₂ β')
        (fun z' x => by
          have h1 := hFP_R.pos.2.2.2.2.2.2 (coEval β' z') x
          have hpz : ∀ (u : Finset (Fin r₂)), ∏ a ∈ u, z' ^ (β' a * α' a) = z' ^ (∑ a ∈ u, β' a * α' a) := fun u => by
            induction u using Finset.induction_on with
            | empty => simp
            | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
          have hwt : wtEval α' (coEval β' z') = z' ^ 2 := by
            apply Units.ext
            change (∏ a, (z' ^ β' a) ^ α' a : kˣ).val = z'.val ^ 2
            simp_rw [← zpow_mul]; rw [hpz Finset.univ,
              show ∑ a, β' a * α' a = PinCheck.dot α' β' from Finset.sum_congr rfl fun a _ => mul_comm _ _,
              hpair', show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; rfl
          rw [hwt, show T_k.t (coEval β' z') = corootHom w₂ β' z' from Units.ext (ht_k _)] at h1
          exact mul_inv_eq_iff_eq_mul.mp h1)
        (fun q r => by
          have h1 := congrArg Subtype.val (hFP_R.ratio q r)
          change PinTurns.turn (fun x => (U_R x).val) (fun x => (V_R x).val) q =
            T_k.t (coEval β' (q / r)) * PinTurns.turn (fun x => (U_R x).val) (fun x => (V_R x).val) r at h1
          rwa [show T_k.t (coEval β' (q / r)) = corootHom w₂ β' (q / r) from Units.ext (ht_k _)] at h1) s t z hz
      exact h
    -- Helper: reduce a product `U (a₀ * s) * V (b₀ * t) = V (b₀ * t / z) * torUnit w₂ (coEval β z) * U (a₀ * s / z)`!
    have hred_ex : ∀ (s t z : v.valuationSubring) (hzv : v z.val = 1),
        z.val = 1 + (a₀ : E) * (b₀ : E) * s.val * t.val →
        let zU := Units.mk0 z.val (fun h0 => by rw [h0, map_zero] at hzv; exact zero_ne_one hzv)
        let zk := Units.mk0 (red_OE z) (fun h0 => lt_irrefl 1 (hzv ▸ (hred_ker z).mp h0))
        (U_R ((lam : k) * red_OE s)).val * (V_R ((mu : k) * red_OE t)).val =
          (V_R ((mu : k) * red_OE t / (zk : k))).val * torUnit w₂ (coEval β zk) *
          (U_R ((lam : k) * red_OE s / (zk : k))).val := by
      intro s t z hzv hz zU zk
      have hz_inv_mem : zU.inv ∈ v.valuationSubring := by
        change v z.val⁻¹ ≤ 1; rw [map_inv₀, hzv, inv_one]
      let zi : v.valuationSubring := ⟨zU.inv, hz_inv_mem⟩
      have hzi_red : red_OE zi = (zk.val)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        have hzz : zi * z = 1 := Subtype.ext (show z.val⁻¹ * z.val = 1 from inv_mul_cancel₀ zU.ne_zero)
        change red_OE zi * red_OE z = 1
        rw [← map_mul, hzz, map_one]
      have hLHS := hex_G ((a₀ : E) * s.val) ((b₀ : E) * t.val) zU (by change z.val = _; rw [hz]; ring)
      apply Units.ext; apply Matrix.ext; intro i j
      have hM_red : ∀ (A B : (Matrix (Fin m) (Fin m) E)ˣ)
          (hA : ∀ a b, v (A.val a b) ≤ 1) (hB : ∀ a b, v (B.val a b) ≤ 1)
          (hAB : ∀ a b, v ((A * B).val a b) ≤ 1) (a b : Fin m),
          red_OE ⟨(A * B).val a b, hAB a b⟩ =
            ∑ l, red_OE ⟨A.val a l, hA a l⟩ * red_OE ⟨B.val l b, hB l b⟩ := fun A B hA hB hAB a b => by
        rw [show (⟨(A * B).val a b, hAB a b⟩ : v.valuationSubring) =
          ∑ l, ⟨A.val a l, hA a l⟩ * ⟨B.val l b, hB l b⟩ from Subtype.ext (by
            change (A.val * B.val) a b = _; rw [Matrix.mul_apply]; push_cast; rfl), map_sum]
        exact Finset.sum_congr rfl fun l _ => map_mul red_OE _ _
      have htor_le : ∀ i j, v ((torUnit w₂ (coEval β zU)).val i j) ≤ 1 := fun i j => by
        by_cases hij : i = j
        · subst hij; simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
          change v ((∏ a, (zU ^ β a) ^ w₂ i a : Eˣ) : E) ≤ 1
          have h1 : ∀ u : Finset (Fin r₂), v ((∏ a ∈ u, (zU ^ β a) ^ w₂ i a : Eˣ) : E) = 1 := fun u => by
            induction u using Finset.induction_on with
            | empty => simp
            | insert a u ha ih =>
              rw [Finset.prod_insert ha, Units.val_mul, map_mul, ih, mul_one,
                Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀,
                show v (zU : E) = 1 from hzv, one_zpow, one_zpow]
          exact (h1 Finset.univ).le
        · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]
      have htor_red : ∀ i j, red_OE ⟨(torUnit w₂ (coEval β zU)).val i j, htor_le i j⟩ =
          (torUnit w₂ (coEval β zk)).val i j := fun i j => by
        by_cases hij : i = j
        · subst hij; simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
          let zOE : v.valuationSubringˣ := ⟨z, zi, Subtype.ext (mul_inv_cancel₀ zU.ne_zero),
            Subtype.ext (inv_mul_cancel₀ zU.ne_zero)⟩
          have hzOE_red : Units.map red_OE.toMonoidHom zOE = zk := Units.ext rfl
          have hzOE_E : Units.map v.valuationSubring.subtype.toMonoidHom zOE = zU := Units.ext rfl
          have htor_le_p : v ((∏ a, (zU ^ β a) ^ w₂ i a : Eˣ) : E) ≤ 1 := by
            simpa [torUnit, diagUnit, coEval] using htor_le i i
          have heq : (⟨((∏ a, (zU ^ β a) ^ w₂ i a : Eˣ) : E), htor_le_p⟩ : v.valuationSubring) =
              ((∏ a, (zOE ^ β a) ^ w₂ i a : v.valuationSubringˣ) : v.valuationSubring) := by
            apply Subtype.ext
            have h1 : Units.map v.valuationSubring.subtype.toMonoidHom (∏ a, (zOE ^ β a) ^ w₂ i a) =
                ∏ a, (zU ^ β a) ^ w₂ i a := by
              rw [map_prod]; exact Finset.prod_congr rfl fun a _ => by rw [map_zpow, map_zpow, hzOE_E]
            exact congrArg Units.val h1.symm
          have h2 : Units.map red_OE.toMonoidHom (∏ a, (zOE ^ β a) ^ w₂ i a) = ∏ a, (zk ^ β a) ^ w₂ i a := by
            rw [map_prod]; exact Finset.prod_congr rfl fun a _ => by rw [map_zpow, map_zpow, hzOE_red]
          exact (congrArg red_OE heq).trans (congrArg Units.val h2)
        · simp only [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]
          exact map_zero red_OE
      have hL_le : ∀ i j, v (((U ((a₀ : E) * s.val)).val * (V ((b₀ : E) * t.val)).val).val i j) ≤ 1 := fun i j => by
        rw [show ((U ((a₀ : E) * s.val)).val * (V ((b₀ : E) * t.val)).val).val i j =
          ∑ l, (U ((a₀ : E) * s.val)).val.val i l * (V ((b₀ : E) * t.val)).val.val l j from Matrix.mul_apply]
        refine hval_sum_le _ _ fun l _ => ?_
        rw [map_mul]; exact mul_le_one' (hU_le s i l) (hV_le t l j)
      have hR1_le : ∀ i j, v (((V ((b₀ : E) * (t * zi).val)).val * torUnit w₂ (coEval β zU)).val i j) ≤ 1 := fun i j => by
        rw [show ((V ((b₀ : E) * (t * zi).val)).val * torUnit w₂ (coEval β zU)).val i j =
          ∑ l, (V ((b₀ : E) * (t * zi).val)).val.val i l * (torUnit w₂ (coEval β zU)).val l j from Matrix.mul_apply]
        refine hval_sum_le _ _ fun l _ => ?_
        rw [map_mul]; exact mul_le_one' (hV_le (t * zi) i l) (htor_le l j)
      have hR_le : ∀ i j, v (((V ((b₀ : E) * (t * zi).val)).val * torUnit w₂ (coEval β zU) * (U ((a₀ : E) * (s * zi).val)).val).val i j) ≤ 1 := fun i j => by
        rw [show ((V ((b₀ : E) * (t * zi).val)).val * torUnit w₂ (coEval β zU) * (U ((a₀ : E) * (s * zi).val)).val).val i j =
          ∑ l, ((V ((b₀ : E) * (t * zi).val)).val * torUnit w₂ (coEval β zU)).val i l * (U ((a₀ : E) * (s * zi).val)).val.val l j from Matrix.mul_apply]
        refine hval_sum_le _ _ fun l _ => ?_
        rw [map_mul]; exact mul_le_one' (hR1_le i l) (hU_le (s * zi) l j)
      have ht_arg : (b₀ : E) * t.val / zU.val = (b₀ : E) * (t * zi).val := by
        change (b₀ : E) * t.val / z.val = (b₀ : E) * (t.val * z.val⁻¹); rw [div_eq_mul_inv, mul_assoc]
      have hs_arg : (a₀ : E) * s.val / zU.val = (a₀ : E) * (s * zi).val := by
        change (a₀ : E) * s.val / z.val = (a₀ : E) * (s.val * z.val⁻¹); rw [div_eq_mul_inv, mul_assoc]
      rw [ht_arg, hs_arg] at hLHS
      have hEq_r : red_OE ⟨((U ((a₀ : E) * s.val)).val * (V ((b₀ : E) * t.val)).val).val i j, hL_le i j⟩ =
          red_OE ⟨((V ((b₀ : E) * (t * zi).val)).val * torUnit w₂ (coEval β zU) * (U ((a₀ : E) * (s * zi).val)).val).val i j, hR_le i j⟩ :=
        congrArg red_OE (Subtype.ext (congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.val i j) hLHS))
      rw [hM_red _ _ (hU_le s) (hV_le t) hL_le i j,
          hM_red _ _ hR1_le (hU_le (s * zi)) hR_le i j] at hEq_r
      have hLHS_eq : ∑ l, red_OE ⟨(U ((a₀ : E) * s.val)).val.val i l, hU_le s i l⟩ *
          red_OE ⟨(V ((b₀ : E) * t.val)).val.val l j, hV_le t l j⟩ =
          ((U_R ((lam : k) * red_OE s)).val * (V_R ((mu : k) * red_OE t)).val).val i j := by
        change _ = ((U_R _).val.val * (V_R _).val.val) i j; rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ => by
          rw [hU_red s (hU_le s) (hU_lei s) i l, hV_red t (hV_le t) (hV_lei t) l j]
      have hR1_eq : ∀ l, red_OE ⟨((V ((b₀ : E) * (t * zi).val)).val * torUnit w₂ (coEval β zU)).val i l, hR1_le i l⟩ =
          ((V_R ((mu : k) * red_OE t / (zk : k))).val * torUnit w₂ (coEval β zk)).val i l := fun l => by
        rw [hM_red (V ((b₀ : E) * (t * zi).val)).val (torUnit w₂ (coEval β zU)) (hV_le (t * zi)) htor_le hR1_le i l]
        change _ = ((V_R _).val.val * (torUnit w₂ (coEval β zk)).val) i l; rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hV_red (t * zi) (hV_le (t * zi)) (hV_lei (t * zi)) i q, htor_red q l]
        congr 3; rw [map_mul, hzi_red, div_eq_mul_inv, mul_assoc]
      have hRHS_eq : ∑ l, red_OE ⟨((V ((b₀ : E) * (t * zi).val)).val * torUnit w₂ (coEval β zU)).val i l, hR1_le i l⟩ *
          red_OE ⟨(U ((a₀ : E) * (s * zi).val)).val.val l j, hU_le (s * zi) l j⟩ =
          ((V_R ((mu : k) * red_OE t / (zk : k))).val * torUnit w₂ (coEval β zk) *
            (U_R ((lam : k) * red_OE s / (zk : k))).val).val i j := by
        change _ = (((V_R _).val * torUnit w₂ (coEval β zk)).val * (U_R _).val.val) i j; rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hR1_eq l, hU_red (s * zi) (hU_le (s * zi)) (hU_lei (s * zi)) l j]
        congr 3; rw [map_mul, hzi_red, div_eq_mul_inv, mul_assoc]
      exact hLHS_eq.symm.trans (hEq_r.trans hRHS_eq)
    -- Compare `v (a₀ * b₀)` with `1`!
    let c : E := (a₀ : E) * (b₀ : E)
    have hUR_inj : Function.Injective (fun x => (U_R x).val) := fun x y h => by
      obtain ⟨q, hq⟩ := hFP_R.pos.2.2.2.2.2.1
      have hmat : (fun b : Fin m × Fin m => ((U_R x).val).val b.1 b.2) =
          fun b => ((U_R y).val).val b.1 b.2 := funext fun b => congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.val b.1 b.2) h
      have hx : MvPolynomial.eval (fun b => ((U_R x).val).val b.1 b.2) q = x := hq x
      have hy : MvPolynomial.eval (fun b => ((U_R y).val).val b.1 b.2) q = y := hq y
      rw [hmat] at hx; exact hx.symm.trans hy
    have hVR_wt' : ∀ x i j, (V_R x).val.val i j ≠ 0 →
        ∃ d : ℕ, w₂ i - w₂ j = -((d : ℤ) • α') ∧ (d = 0 → i = j ∧ (V_R x).val.val i j = 1) :=
      fun x i j hne => let ⟨d, hd, h0⟩ := hVR_wt x i j hne; ⟨d, by simpa [smul_neg] using hd, h0⟩
    have hb_V : ∀ z : kˣ, ∀ y : k,
        corootHom w₂ β' z * (V_R y).val = (V_R (y / z.val ^ 2)).val * corootHom w₂ β' z := by
      intro z y
      have h1 := hFP_R.neg.2.2.2.2.2.2 (coEval β' z) y
      have hwt : wtEval (-α') (coEval β' z) = (z ^ 2)⁻¹ := by
        rw [eval_pair, show pairing (-α') β' = -PinCheck.dot α' β' by
          simp [pairing, PinCheck.dot, Finset.sum_neg_distrib],
          hpair', zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      rw [hwt] at h1
      have hts : T_k.t (coEval β' z) = corootHom w₂ β' z := Units.ext (ht_k _)
      rw [hts] at h1
      simpa [div_eq_mul_inv, mul_comm] using mul_inv_eq_iff_eq_mul.mp h1
    have hbruhat := pair_bruhat_unique w₂ α' β' hpair'
      (fun x => (U_R x).val) (fun x => (V_R x).val) (corootHom w₂ β) (corootHom w₂ β')
      hFP_R.pos.2.2.1 hFP_R.pos.2.1 hUR_inj
      hFP_R.neg.2.2.1 hFP_R.neg.2.1
      hUR_wt hUR_diag hVR_wt'
      (fun z i j hne => by by_contra h; simp [corootHom, torUnit, diagUnit, Matrix.diagonal_apply_ne _ h] at hne)
      (fun z i j hne => by by_contra h; simp [corootHom, torUnit, diagUnit, Matrix.diagonal_apply_ne _ h] at hne)
      (fun z y => by
        have h1 := hFP_R.neg.2.2.2.2.2.2 (coEval β z) y
        have hwt : wtEval (-α') (coEval β z) = (z ^ 2)⁻¹ := by
          rw [eval_pair, show pairing (-α') β = -PinCheck.dot α' β by
            simp [pairing, PinCheck.dot, Finset.sum_neg_distrib],
            hpair, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        rw [hwt] at h1
        have hts : T_k.t (coEval β z) = corootHom w₂ β z := Units.ext (ht_k _)
        rw [hts] at h1
        simpa [div_eq_mul_inv, mul_comm] using mul_inv_eq_iff_eq_mul.mp h1)
    have hbruhat_sym := pair_bruhat_unique w₂ α' β' hpair'
      (fun x => (U_R x).val) (fun x => (V_R x).val) (corootHom w₂ β') (corootHom w₂ β)
      hFP_R.pos.2.2.1 hFP_R.pos.2.1 hUR_inj
      hFP_R.neg.2.2.1 hFP_R.neg.2.1
      hUR_wt hUR_diag hVR_wt'
      (fun z i j hne => by by_contra h; simp [corootHom, torUnit, diagUnit, Matrix.diagonal_apply_ne _ h] at hne)
      (fun z i j hne => by by_contra h; simp [corootHom, torUnit, diagUnit, Matrix.diagonal_apply_ne _ h] at hne)
      hb_V
    have hvc : v c = 1 := by
      rcases lt_trichotomy (v c) 1 with hlt | heq | hgt
      · exfalso
        -- Pick `t₀ ∈ k` with `t₀ ≠ 0` and `1 + lam * mu * t₀ ≠ 0`!
        let bad : Finset k := {0, -((lam * mu : kˣ) : k)⁻¹}
        obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset bad
        have ht₀_ne : t₀ ≠ 0 := fun h0 => ht₀ (by simp [bad, h0])
        have hz₀_ne : 1 + (lam : k) * (mu : k) * t₀ ≠ 0 := fun h0 => ht₀ (by
          simp only [bad, Finset.mem_insert, Finset.mem_singleton]; right
          have hlm : (lam : k) * (mu : k) ≠ 0 := mul_ne_zero lam.ne_zero mu.ne_zero
          have : (lam : k) * (mu : k) * t₀ = -1 := eq_neg_of_add_eq_zero_right h0
          rw [Units.val_mul]; field_simp [hlm]; linear_combination this)
        obtain ⟨t, ht⟩ := hred_surj t₀
        have hct_lt : v (c * t.val) < 1 := by
          rw [map_mul]
          calc v c * v t.val ≤ v c * 1 := mul_le_mul' le_rfl t.2
            _ = v c := mul_one _
            _ < 1 := hlt
        let z : v.valuationSubring := ⟨1 + c * t.val,
          (v.map_add_le_max' _ _).trans (max_le (by simp) hct_lt.le)⟩
        have hzv : v z.val = 1 := hval_add_one hct_lt
        have hz_red : red_OE z = 1 := by
          have : z - 1 = ⟨c * t.val, hct_lt.le⟩ := Subtype.ext (by simp [z])
          exact sub_eq_zero.mp (by rw [← map_one red_OE, ← map_sub, this]; exact (hred_ker _).mpr hct_lt)
        have h1 := hred_ex 1 t z hzv (by change 1 + c * t.val = 1 + c * 1 * t.val; ring)
        have h2 := hex_R (lam : k) ((mu : k) * t₀) (Units.mk0 _ hz₀_ne) (by change 1 + _ = _; ring)
        have h1' : (U_R (lam : k)).val * (V_R ((mu : k) * t₀)).val =
            (V_R ((mu : k) * t₀)).val * torUnit w₂ (coEval β 1) * (U_R (lam : k)).val := by
          have hzk1 : Units.mk0 (red_OE z) (fun h0 => lt_irrefl 1 (hzv ▸ (hred_ker z).mp h0)) = 1 :=
            Units.ext hz_red
          rw [map_one, mul_one, ht, hzk1] at h1
          simpa using h1
        have h3 : (V_R ((mu : k) * t₀)).val * torUnit w₂ (coEval β 1) * (U_R (lam : k)).val =
            (V_R (((mu : k) * t₀) / (1 + (lam : k) * (mu : k) * t₀))).val *
            torUnit w₂ (coEval β' (Units.mk0 _ hz₀_ne)) *
            (U_R ((lam : k) / (1 + (lam : k) * (mu : k) * t₀))).val := by
          simpa [Units.mk0] using h1'.symm.trans h2
        have hlam_eq := hbruhat _ _ _ _ 1 (Units.mk0 _ hz₀_ne) h3
        have hz1 : 1 + (lam : k) * (mu : k) * t₀ = 1 :=
          mul_left_cancel₀ lam.ne_zero (by
            have hmul := (eq_div_iff hz₀_ne).mp hlam_eq
            linear_combination hmul)
        exact mul_ne_zero (mul_ne_zero lam.ne_zero mu.ne_zero) ht₀_ne (by linear_combination hz1)
      · exact heq
      · exfalso
        obtain ⟨w₀, hw₀⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset k)
        have hw₀_ne : w₀ ≠ 0 := fun h0 => hw₀ (by simp [h0])
        have hw₁_ne : 1 + w₀ ≠ 0 := fun h0 => hw₀ (by simp [eq_neg_of_add_eq_zero_right h0])
        obtain ⟨w, hw⟩ := hred_surj w₀
        have hc_ne : c ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
        have ht_lt : v (c⁻¹ * w.val) < 1 := by
          rw [map_mul, map_inv₀]
          calc (v c)⁻¹ * v w.val ≤ (v c)⁻¹ * 1 := mul_le_mul' le_rfl w.2
            _ = (v c)⁻¹ := mul_one _
            _ < 1 := inv_lt_one_of_one_lt₀ hgt
        let t : v.valuationSubring := ⟨c⁻¹ * w.val, ht_lt.le⟩
        have ht_red : red_OE t = 0 := (hred_ker t).mpr ht_lt
        let z : v.valuationSubring := 1 + w
        have hzv : v z.val = 1 := le_antisymm z.2 (by
          by_contra hlt; push Not at hlt
          exact hw₁_ne (by simpa [z, map_add, map_one, hw] using (hred_ker z).mpr hlt))
        have h1 := hred_ex 1 t z hzv (by
          change 1 + w.val = 1 + c * 1 * (c⁻¹ * w.val); rw [mul_one, mul_inv_cancel_left₀ hc_ne])
        have hV0_one : (V_R 0).val = 1 := hFP_R.neg.2.1
        simp only [map_one, mul_one, ht_red, mul_zero, zero_div, hV0_one, one_mul] at h1
        have hzne : red_OE z ≠ 0 := fun h0 => hw₁_ne (by simpa [z, map_add, map_one, hw] using h0)
        have hb1' : torUnit w₂ (coEval β' 1) = (1 : (Matrix (Fin m) (Fin m) k)ˣ) :=
          Units.ext (Matrix.ext fun i j => by by_cases hij : i = j <;> simp [coEval, torUnit, diagUnit, hij])
        have h3 : (V_R 0).val * torUnit w₂ (coEval β' 1) * (U_R (lam : k)).val =
            (V_R 0).val * torUnit w₂ (coEval β (Units.mk0 (red_OE z) hzne)) *
            (U_R ((lam : k) / red_OE z)).val := by
          rw [hV0_one, hb1', one_mul, one_mul, one_mul]; exact h1
        have hlam_eq := hbruhat_sym 0 (lam : k) 0 ((lam : k) / red_OE z) 1 (Units.mk0 (red_OE z) hzne) h3
        have hz1 : red_OE z = 1 :=
          mul_left_cancel₀ lam.ne_zero (by
            have := (eq_div_iff hzne).mp hlam_eq; linear_combination this)
        exact hw₀_ne (by simpa [z, map_add, map_one, hw] using hz1)
    -- First show `lam * mu = c_k` using a single generic `zk` with `zk ≠ 0, 1` and `z2_val ≠ 0`!
    let c_k : k := red_OE ⟨c, hvc.le⟩
    have hc_k_ne : c_k ≠ 0 := fun h0 => lt_irrefl 1 (by simpa [hvc] using (hred_ker ⟨c, hvc.le⟩).mp h0)
    have hlam_mu_eq : (lam : k) * (mu : k) = c_k := by
      have hlm_ne : (lam : k) * (mu : k) ≠ 0 := mul_ne_zero lam.ne_zero mu.ne_zero
      let bad : Finset k := {0, 1, 1 - c_k / ((lam : k) * (mu : k))}
      obtain ⟨z₀, hz₀⟩ := Infinite.exists_notMem_finset bad
      have hz₀_ne : z₀ ≠ 0 := fun h0 => hz₀ (by simp [bad, h0])
      have hz₀_ne1 : z₀ ≠ 1 := fun h0 => hz₀ (by simp [bad, h0])
      let z2_val : k := 1 + (lam : k) * ((mu : k) * (c_k⁻¹ * (z₀ - 1)))
      have hz2_ne : z2_val ≠ 0 := fun h0 => hz₀ (by
        simp only [bad, Finset.mem_insert, Finset.mem_singleton]; right; right
        have h1 : (lam : k) * (mu : k) * (z₀ - 1) = -c_k := by
          have := congrArg (c_k * ·) h0; simp only [z2_val, mul_zero] at this
          field_simp [hc_k_ne] at this; linear_combination this
        field_simp [hlm_ne]; linear_combination h1)
      let zk : kˣ := Units.mk0 z₀ hz₀_ne
      obtain ⟨z, hz⟩ := hred_surj z₀
      have hzv : v z.val = 1 := le_antisymm z.2 (by
        by_contra hlt; push Not at hlt; exact hz₀_ne (hz.symm.trans ((hred_ker z).mpr hlt)))
      have hc_ne : c ≠ 0 := fun h0 => by rw [h0, map_zero] at hvc; exact zero_ne_one hvc
      let t : v.valuationSubring := ⟨c⁻¹ * (z.val - 1), show v (c⁻¹ * (z.val - 1)) ≤ 1 by
        rw [map_mul, map_inv₀, hvc, inv_one, one_mul, sub_eq_add_neg]
        exact (v.map_add_le_max' _ _).trans (max_le z.2 (by change v (-1) ≤ 1; rw [v.map_neg, map_one]))⟩
      have ht_red : red_OE t = c_k⁻¹ * (z₀ - 1) := by
        have hm := congrArg red_OE (show (⟨c, hvc.le⟩ : v.valuationSubring) * t = z - 1 from
          Subtype.ext (by change c * (c⁻¹ * (z.val - 1)) = z.val - 1; exact mul_inv_cancel_left₀ hc_ne _))
        rw [map_mul, map_sub, map_one, hz] at hm
        rw [← inv_mul_cancel_left₀ hc_k_ne (red_OE t), hm]
      have h1 := hred_ex 1 t z hzv (by
        change z.val = 1 + c * 1 * (c⁻¹ * (z.val - 1)); rw [mul_one, mul_inv_cancel_left₀ hc_ne]; ring)
      rw [map_one, mul_one, show Units.mk0 (red_OE z) _ = zk from Units.ext hz, ht_red] at h1
      have h2 := hex_R (lam : k) ((mu : k) * (c_k⁻¹ * (z₀ - 1))) (Units.mk0 z2_val hz2_ne) rfl
      let s1 : k := (mu : k) * (c_k⁻¹ * (z₀ - 1)) / z₀
      let t1 : k := (lam : k) / z₀
      let s2 : k := (mu : k) * (c_k⁻¹ * (z₀ - 1)) / z2_val
      let t2 : k := (lam : k) / z2_val
      have heq12 : (V_R s1).val * torUnit w₂ (coEval β zk) * (U_R t1).val =
          (V_R s2).val * torUnit w₂ (coEval β' (Units.mk0 z2_val hz2_ne)) * (U_R t2).val :=
        h1.symm.trans h2
      have hlam_eq : t1 = t2 := hbruhat s1 t1 s2 t2 zk (Units.mk0 z2_val hz2_ne) heq12
      have hz2_eq : z2_val = z₀ := by
        have h1' := (div_eq_div_iff hz₀_ne hz2_ne).mp hlam_eq
        exact mul_left_cancel₀ lam.ne_zero h1'
      have hmul0 : ((lam : k) * (mu : k) - c_k) * (z₀ - 1) = 0 := by
        have := congrArg (c_k * ·) hz2_eq; simp only [z2_val] at this
        field_simp [hc_k_ne] at this; linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hz₀_ne1))
    -- Now `v c = 1` and `lam * mu = c_k`: for every `z̄ ∈ kˣ`, prove `coroot β z̄ = coroot β' z̄`!
    have hco_eq : ∀ zk : kˣ, torUnit w₂ (coEval β zk) = torUnit w₂ (coEval β' zk) := by
      intro zk
      obtain ⟨z, hz⟩ := hred_surj zk.val
      have hzv : v z.val = 1 := le_antisymm z.2 (by
        by_contra hlt; push Not at hlt; exact zk.ne_zero (hz.symm.trans ((hred_ker z).mpr hlt)))
      have hc_ne : c ≠ 0 := fun h0 => by rw [h0, map_zero] at hvc; exact zero_ne_one hvc
      let t : v.valuationSubring := ⟨c⁻¹ * (z.val - 1), show v (c⁻¹ * (z.val - 1)) ≤ 1 by
        rw [map_mul, map_inv₀, hvc, inv_one, one_mul, sub_eq_add_neg]
        exact (v.map_add_le_max' _ _).trans (max_le z.2 (by change v (-1) ≤ 1; rw [v.map_neg, map_one]))⟩
      have h1 := hred_ex 1 t z hzv (by
        change z.val = 1 + c * 1 * (c⁻¹ * (z.val - 1)); rw [mul_one, mul_inv_cancel_left₀ hc_ne]; ring)
      rw [map_one, mul_one] at h1
      have ht_red : red_OE t = c_k⁻¹ * (zk.val - 1) := by
        have hm := congrArg red_OE (show (⟨c, hvc.le⟩ : v.valuationSubring) * t = z - 1 from
          Subtype.ext (by change c * (c⁻¹ * (z.val - 1)) = z.val - 1; exact mul_inv_cancel_left₀ hc_ne _))
        rw [map_mul, map_sub, map_one, hz] at hm
        rw [← inv_mul_cancel_left₀ hc_k_ne (red_OE t), hm]
      have hzk_eq : Units.mk0 (red_OE z) (by rw [hz]; exact zk.ne_zero) = zk := Units.ext hz
      rw [hzk_eq, ht_red] at h1
      have h2 := hex_R (lam : k) ((mu : k) * (c_k⁻¹ * (zk.val - 1))) zk (by
        rw [← mul_assoc, ← mul_assoc, hlam_mu_eq, mul_inv_cancel₀ hc_k_ne, one_mul]; ring)
      have h3 := h1.symm.trans h2
      exact mul_left_cancel (mul_right_cancel h3)
    have hβ_eq : β = β' := coroot_eq_of_torUnit_eq w₂ hspan_w₂ β β' hco_eq
    rwa [hβ_eq]
  ext ⟨α, β⟩
  constructor
  · exact hcoroot_eq α β
  · intro hR
    have hα_G : α ∈ D₂.image Prod.fst := hroots_eq.symm ▸ Finset.mem_image.mpr ⟨(α, β), hR, rfl⟩
    obtain ⟨⟨α', β'⟩, hG, rfl⟩ := Finset.mem_image.mp hα_G
    have hG_in_R := hcoroot_eq α' β' hG
    obtain ⟨_, hpairG, gG, _, hgG⟩ := (hM_R.2.2.2.2.2.2 α' β').mp hG_in_R
    obtain ⟨_, hpairR, gR, _, hgR⟩ := (hM_R.2.2.2.2.2.2 α' β).mp hR
    have heq : β' = β := PinMatrix.coroot_unique hspan_w₂ hpairG hpairR gG gR hgG hgR
    rwa [← heq]

end
end V4UMPA
