import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.CenterTorus

-- Extract the root permutation proved inside the community proof
-- V4RemoveFiniteCentralCharacter.CenterTorus.torusWeightAction.
namespace V4ICCDL
noncomputable section
open Filter Topology MvPolynomial
open scoped BigOperators Classical
private lemma prod_zpow_sum967 {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (a : G) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ f i) = a ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

set_option maxHeartbeats 1600000 in
/-- Extract the linear weight action `a : Γ →* (X ≃ₗ[ℤ] X)` with `a g (w i) = w (σ g i)`
and its transpose `R : Γ →* (X ≃ₗ[ℤ] X)` with `pair (w (σ g i)) (R g e) = pair (w i) e`
preserving `Z_X = {e | ∀ d ∈ D, pair d.1 e = 0}`. -/
theorem action967
    {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    {Γ : Type} [Group Γ]
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (σ : Γ →* Equiv.Perm (Fin n))
    (hmd : V4WTDU.md B G w D)
    (hstab : ∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) :
    ∃ (a R : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))),
      (∀ g i, a g (w i) = w (σ g i)) ∧
      (∀ g x y, V4WTDU.pair (a g x) (R g y) = V4WTDU.pair x y) ∧
      (∀ g i e, V4WTDU.pair (w (σ g i)) (R g e) = V4WTDU.pair (w i) e) ∧
      (∀ g : Γ, ∀ d ∈ D, (a g d.1, R g d.2) ∈ D) := by
  have hw_span := hmd.2.2.2.1
  have htor := hmd.2.2.2.2.1
  have hmax := hmd.2.2.2.2.2.1
  have hroots := hmd.2.2.2.2.2.2
  have hbasis : ∀ k : Fin r, ∃ e : Fin n → ℤ, ∀ j, Pi.single (M := fun _ : Fin r => ℤ) k 1 j = ∑ i, e i * w i j :=
    fun k => hw_span (Pi.single (M := fun _ : Fin r => ℤ) k 1)
  choose e_bas he_bas using hbasis
  have hlin_exists : ∀ g : Γ, ∃ f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ), ∀ i, f (w i) = w (σ g i) := by
    intro g
    let u : Fin r → Fin r → ℤ := fun k j => ∑ i : Fin n, e_bas k i * w (σ g i) j
    let f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
      { toFun := fun x j => ∑ k : Fin r, x k * u k j
        map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by ext j; simp [Finset.mul_sum, mul_assoc] }
    refine ⟨f, fun i => ?_⟩
    apply ev_eq_imp_eq (B := B)
    intro t
    obtain ⟨x, hxG, hxval⟩ := htor t
    obtain ⟨y, hyG, hyval⟩ := hstab g⁻¹ x hxG
    have hydiag : ∀ p q : Fin n, y.val p q =
        if p = q then (V4WTDU.ev t (w (σ g p))).val else 0 := by
      intro p q
      have h1 := hyval (σ g p) (σ g q)
      have hsp : σ g⁻¹ (σ g p) = p := by rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      have hsq : σ g⁻¹ (σ g q) = q := by rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hsp, hsq, hxval] at h1
      rw [h1, V4WTDU.T, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : σ g p ≠ σ g q := fun h => hpq ((σ g).injective h)
        simp [hpq, hne]
    have hycomm : ∀ s : Fin r → Bˣ, Commute y.val (V4WTDU.T w s) := by
      intro s
      change y.val * V4WTDU.T w s = V4WTDU.T w s * y.val
      ext p q
      simp only [Matrix.mul_apply, V4WTDU.T, Matrix.diagonal_apply, hydiag]
      by_cases hpq : p = q
      · subst hpq
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        exact mul_comm _ _
      · have hL : ∑ a : Fin n,
            (if p = a then (V4WTDU.ev t (w (σ g p))).val else 0) *
            (if a = q then (V4WTDU.ev s (w a)).val else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            split_ifs with h1 h2
            · exact (hpq (h1.trans h2)).elim
            · simp
            · simp
            · simp
        have hR : ∑ a : Fin n,
            (if p = a then (V4WTDU.ev s (w p)).val else 0) *
            (if a = q then (V4WTDU.ev t (w (σ g a))).val else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            split_ifs with h1 h2
            · exact (hpq (h1.trans h2)).elim
            · simp
            · simp
            · simp
        rw [hL, hR]
    obtain ⟨t', ht'⟩ := hmax y hyG hycomm
    have hdiag_eq : ∀ p : Fin n, V4WTDU.ev t' (w p) = V4WTDU.ev t (w (σ g p)) := by
      intro p
      apply Units.ext
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M p p) ht'
      rw [hydiag p p, ite_eq_left_iff.mpr (fun h => (h rfl).elim), V4WTDU.T, Matrix.diagonal_apply_eq] at h1
      exact h1.symm
    have ht'_eq : ∀ k : Fin r, t' k = V4WTDU.ev t (u k) := by
      intro k
      have h1 : t' k = ∏ p : Fin n, (V4WTDU.ev t' (w p)) ^ (e_bas k p) := by
        simp only [V4WTDU.ev]
        simp_rw [← Finset.prod_zpow]
        rw [Finset.prod_comm]
        have hinner : ∀ j : Fin r, ∏ p : Fin n, (t' j ^ w p j) ^ e_bas k p =
            t' j ^ (Pi.single (M := fun _ : Fin r => ℤ) k 1 j) := by
          intro j
          rw [he_bas k j]
          simp only [← zpow_mul, mul_comm (w _ j) (e_bas k _)]
          rw [prod_zpow_sum967]
        simp_rw [hinner]
        rw [Finset.prod_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [h1]
      simp_rw [hdiag_eq]
      simp only [V4WTDU.ev, u]
      simp_rw [← Finset.prod_zpow]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [← zpow_mul, mul_comm (w (σ g _) j) (e_bas k _)]
      rw [prod_zpow_sum967]
    have hfw : V4WTDU.ev t (f (w i)) = V4WTDU.ev t' (w i) := by
      simp only [V4WTDU.ev, ht'_eq, f, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [← Finset.prod_zpow]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [← zpow_mul, mul_comm (u _ j) (w i _)]
      rw [prod_zpow_sum967]
    rw [hfw, hdiag_eq i]
  choose a_lin ha_lin using hlin_exists
  have ha_uniq : ∀ (f₁ f₂ : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)),
      (∀ i, f₁ (w i) = f₂ (w i)) → f₁ = f₂ := by
    intro f₁ f₂ hf
    apply LinearMap.ext
    intro x
    obtain ⟨e, he⟩ := hw_span x
    have hx : x = ∑ i : Fin n, e i • w i := by
      ext k; simp [Finset.sum_apply, he k]
    rw [hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul, hf i]
  have ha_one : a_lin 1 = LinearMap.id :=
    ha_uniq _ _ fun i => by rw [ha_lin 1 i, map_one]; rfl
  have ha_mul : ∀ g h : Γ, a_lin (g * h) = (a_lin g).comp (a_lin h) := fun g h =>
    ha_uniq _ _ fun i => by rw [ha_lin (g * h) i, map_mul, LinearMap.comp_apply, ha_lin h i, ha_lin g]; rfl
  let a : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :=
    { toFun := fun g =>
        LinearEquiv.ofLinearMap (a_lin g) (a_lin g⁻¹)
          (by rw [← ha_mul, mul_inv_cancel, ha_one])
          (by rw [← ha_mul, inv_mul_cancel, ha_one])
      map_one' := by ext x j; exact congrFun (congrArg (fun f => f x) ha_one) j
      map_mul' := fun g h => by ext x j; exact congrFun (congrArg (fun f => f x) (ha_mul g h)) j }
  let transMap (f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    { toFun := fun y k => V4WTDU.pair (f (Pi.single k 1)) y
      map_add' := fun y₁ y₂ => by
        ext k; simp [V4WTDU.pair, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext k; simp [V4WTDU.pair, Finset.mul_sum, mul_left_comm] }
  have htrans_pair : ∀ (f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (x y : Fin r → ℤ),
      V4WTDU.pair (f x) y = V4WTDU.pair x (transMap f y) := by
    intro f x y
    have hx : x = ∑ k : Fin r, x k • Pi.single k (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [V4WTDU.pair, transMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      map_zsmul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  let R : Γ →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) :=
    { toFun := fun g =>
        LinearEquiv.ofLinearMap (transMap (a g⁻¹).toLinearMap) (transMap (a g).toLinearMap)
          (by
            apply LinearMap.ext; intro y; ext k
            change V4WTDU.pair (a g⁻¹ (Pi.single k 1)) (transMap (a g).toLinearMap y) = y k
            rw [← htrans_pair (a g).toLinearMap]
            have hinv : (a g).toLinearMap (a g⁻¹ (Pi.single k 1)) = Pi.single k 1 := by
              change a_lin g (a_lin g⁻¹ (Pi.single k 1)) = Pi.single k 1
              rw [← LinearMap.comp_apply, ← ha_mul, mul_inv_cancel, ha_one]; rfl
            rw [hinv]
            simp [V4WTDU.pair, Pi.single_apply])
          (by
            apply LinearMap.ext; intro y; ext k
            change V4WTDU.pair (a g (Pi.single k 1)) (transMap (a g⁻¹).toLinearMap y) = y k
            rw [← htrans_pair (a g⁻¹).toLinearMap]
            have hinv : (a g⁻¹).toLinearMap (a g (Pi.single k 1)) = Pi.single k 1 := by
              change a_lin g⁻¹ (a_lin g (Pi.single k 1)) = Pi.single k 1
              rw [← LinearMap.comp_apply, ← ha_mul, inv_mul_cancel, ha_one]; rfl
            rw [hinv]
            simp [V4WTDU.pair, Pi.single_apply])
      map_one' := by
        ext y k
        change V4WTDU.pair (a 1⁻¹ (Pi.single k 1)) y = y k
        simp [V4WTDU.pair, Pi.single_apply]
      map_mul' := fun g h => by
        ext y k
        change V4WTDU.pair (a (g * h)⁻¹ (Pi.single k 1)) y =
          V4WTDU.pair (a g⁻¹ (Pi.single k 1)) (transMap (a h⁻¹).toLinearMap y)
        rw [← htrans_pair (a h⁻¹).toLinearMap, mul_inv_rev, map_mul]
        rfl }
  have hpair_aR : ∀ g x y, V4WTDU.pair (a g x) (R g y) = V4WTDU.pair x y := by
    intro g x y
    change V4WTDU.pair (a g x) (transMap (a g⁻¹).toLinearMap y) = V4WTDU.pair x y
    rw [← htrans_pair (a g⁻¹).toLinearMap]
    have hinv : (a g⁻¹).toLinearMap (a g x) = x := by
      change a_lin g⁻¹ (a_lin g x) = x
      rw [← LinearMap.comp_apply, ← ha_mul, inv_mul_cancel, ha_one]; rfl
    rw [hinv]
  have hpair_w : ∀ g i e, V4WTDU.pair (w (σ g i)) (R g e) = V4WTDU.pair (w i) e := by
    intro g i e
    have hwi : a g (w i) = w (σ g i) := ha_lin g i
    rw [← hwi, hpair_aR]
  have hroot_perm : ∀ g : Γ, ∀ d ∈ D, (a g d.1, R g d.2) ∈ D := by
    intro g d hd
    obtain ⟨⟨hd1_ne, A, hA_ne, hA_wt, hA_tan⟩, hpair2, h_weyl, hhG, hh_conj⟩ := (hroots d.1 d.2).mp hd
    rw [hroots]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro h0
      exact hd1_ne ((a g).injective (h0.trans (map_zero (a g)).symm))
    · let A' : Matrix (Fin n) (Fin n) B := Matrix.of fun i j => A ((σ g)⁻¹ i) ((σ g)⁻¹ j)
      refine ⟨A', ?_, ?_, ?_⟩
      · intro h0
        apply hA_ne
        ext i j
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (σ g i) (σ g j)) h0
        simpa [A'] using hij
      · intro i j hij
        have hwt := hA_wt ((σ g)⁻¹ i) ((σ g)⁻¹ j) hij
        have h1 : w i = a g (w ((σ g)⁻¹ i)) := by
          change w i = a_lin g (w ((σ g)⁻¹ i))
          rw [ha_lin g ((σ g)⁻¹ i), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        have h2 : w j = a g (w ((σ g)⁻¹ j)) := by
          change w j = a_lin g (w ((σ g)⁻¹ j))
          rw [ha_lin g ((σ g)⁻¹ j), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        rw [h1, h2, ← map_sub, hwt]
      · intro f hf
        let permZ : Equiv.Perm (V4WTDU.Z n) :=
          Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodCongr (σ g)⁻¹ (σ g)⁻¹)
        let f' : MvPolynomial (V4WTDU.Z n) B := MvPolynomial.rename permZ f
        have hf' : ∀ x ∈ G, MvPolynomial.eval (V4WTDU.cd x.val x.inv) f' = 0 := by
          intro x hx
          obtain ⟨y, hyG, hy⟩ := hstab g x hx
          have hyval : y.val = Matrix.of fun i j => x.val ((σ g)⁻¹ i) ((σ g)⁻¹ j) := by
            ext i j
            have h1 := hy ((σ g)⁻¹ i) ((σ g)⁻¹ j)
            simpa using h1
          have hyinv : y.inv = Matrix.of fun i j => x.inv ((σ g)⁻¹ i) ((σ g)⁻¹ j) := by
            symm
            refine left_inv_eq_right_inv ?_ y.val_inv
            rw [hyval]
            ext i j
            simp only [Matrix.mul_apply, Matrix.of_apply]
            have hsum := Fintype.sum_equiv (σ g)⁻¹
              (fun k => x.inv ((σ g)⁻¹ i) ((σ g)⁻¹ k) * x.val ((σ g)⁻¹ k) ((σ g)⁻¹ j))
              (fun k => x.inv ((σ g)⁻¹ i) k * x.val k ((σ g)⁻¹ j)) (fun _ => rfl)
            rw [hsum]
            have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M ((σ g)⁻¹ i) ((σ g)⁻¹ j)) x.inv_val
            simpa [Matrix.mul_apply, Matrix.one_apply] using h1
          have hev : MvPolynomial.eval (V4WTDU.cd x.val x.inv) f' =
              MvPolynomial.eval (V4WTDU.cd y.val y.inv) f := by
            rw [MvPolynomial.eval_rename]
            refine congrArg (fun u => MvPolynomial.eval u f) ?_
            funext ⟨b, i, j⟩
            cases b
            · simp only [Function.comp_apply, V4WTDU.cd, permZ, Equiv.prodCongr_apply,
                Equiv.refl_apply, Prod.map_apply, Bool.false_eq_true, ↓reduceIte, hyinv, Matrix.of_apply]
            · simp only [Function.comp_apply, V4WTDU.cd, permZ, Equiv.prodCongr_apply,
                Equiv.refl_apply, Prod.map_apply, ↓reduceIte, hyval, Matrix.of_apply]
          rw [hev]
          exact hf y hyG
        have htan := hA_tan f' hf'
        have hpoly :
            MvPolynomial.eval₂ (Polynomial.C : B →+* Polynomial B)
              (fun z => Polynomial.C (V4WTDU.cd (1 : Matrix (Fin n) (Fin n) B) 1 z) +
                Polynomial.X * Polynomial.C (V4WTDU.cd A' (-A') z)) f =
            MvPolynomial.eval₂ (Polynomial.C : B →+* Polynomial B)
              (fun z => Polynomial.C (V4WTDU.cd (1 : Matrix (Fin n) (Fin n) B) 1 z) +
                Polynomial.X * Polynomial.C (V4WTDU.cd A (-A) z)) f' := by
          rw [MvPolynomial.eval₂_rename]
          refine congrArg (fun u => MvPolynomial.eval₂ (Polynomial.C : B →+* Polynomial B) u f) ?_
          funext ⟨b, i, j⟩
          dsimp only [Function.comp_apply]
          have h1 : V4WTDU.cd (1 : Matrix (Fin n) (Fin n) B) 1 (b, i, j) =
              V4WTDU.cd (1 : Matrix (Fin n) (Fin n) B) 1 (permZ (b, i, j)) := by
            cases b <;> simp [V4WTDU.cd, permZ, Matrix.one_apply]
          have h2 : V4WTDU.cd A' (-A') (b, i, j) = V4WTDU.cd A (-A) (permZ (b, i, j)) := by
            cases b <;> simp [V4WTDU.cd, permZ, A']
          rw [h1, h2]
        rw [hpoly]
        exact htan
    · rw [hpair_aR, hpair2]
    · obtain ⟨h', hh'G, hh'⟩ := hstab g h_weyl hhG
      refine ⟨h', hh'G, fun t => ?_⟩
      let s : Fin r → Bˣ := fun k => V4WTDU.ev t (a g (Pi.single k 1))
      have hs_ev : ∀ x : Fin r → ℤ, V4WTDU.ev s x = V4WTDU.ev t (a g x) := by
        intro x
        have hx : x = ∑ k : Fin r, x k • Pi.single k (1 : ℤ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hx, map_sum]
        simp only [V4WTDU.ev, s]
        simp_rw [← Finset.prod_zpow]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Finset.sum_apply, map_zsmul, Pi.smul_apply, smul_eq_mul, ← zpow_mul,
          mul_comm (a g (Pi.single _ 1) j) (x _)]
        rw [prod_zpow_sum967]
      have hh'val : h'.val = Matrix.of fun i j => h_weyl.val ((σ g)⁻¹ i) ((σ g)⁻¹ j) := by
        ext i j; simpa using hh' ((σ g)⁻¹ i) ((σ g)⁻¹ j)
      have hh'inv : h'.inv = Matrix.of fun i j => h_weyl.inv ((σ g)⁻¹ i) ((σ g)⁻¹ j) := by
        symm
        refine left_inv_eq_right_inv ?_ h'.val_inv
        rw [hh'val]
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply]
        have hsum := Fintype.sum_equiv (σ g)⁻¹
          (fun k => h_weyl.inv ((σ g)⁻¹ i) ((σ g)⁻¹ k) * h_weyl.val ((σ g)⁻¹ k) ((σ g)⁻¹ j))
          (fun k => h_weyl.inv ((σ g)⁻¹ i) k * h_weyl.val k ((σ g)⁻¹ j)) (fun _ => rfl)
        rw [hsum]
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M ((σ g)⁻¹ i) ((σ g)⁻¹ j)) h_weyl.inv_val
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      have hconj_s := hh_conj s
      ext i j
      rw [hh'val, hh'inv]
      have hmul_entry :
          ((Matrix.of fun p q => h_weyl.val ((σ g)⁻¹ p) ((σ g)⁻¹ q)) * V4WTDU.T w t *
            (Matrix.of fun p q => h_weyl.inv ((σ g)⁻¹ p) ((σ g)⁻¹ q))) i j =
          (h_weyl.val * V4WTDU.T w s * h_weyl.inv) ((σ g)⁻¹ i) ((σ g)⁻¹ j) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, V4WTDU.T, Matrix.diagonal_apply]
        have h1 : ∀ k : Fin n,
            (∑ l : Fin n, h_weyl.val ((σ g)⁻¹ i) ((σ g)⁻¹ l) *
              (if l = k then (V4WTDU.ev t (w l)).val else 0)) =
            h_weyl.val ((σ g)⁻¹ i) ((σ g)⁻¹ k) * (V4WTDU.ev s (w ((σ g)⁻¹ k))).val := by
          intro k
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [hs_ev (w ((σ g)⁻¹ k))]
          have hwk : a g (w ((σ g)⁻¹ k)) = w k := by
            change a_lin g (w ((σ g)⁻¹ k)) = w k
            rw [ha_lin g ((σ g)⁻¹ k), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          rw [hwk]
        simp_rw [h1]
        have h2 : ∀ k : Fin n,
            (∑ l : Fin n, h_weyl.val ((σ g)⁻¹ i) l *
              (if l = k then (V4WTDU.ev s (w l)).val else 0)) =
            h_weyl.val ((σ g)⁻¹ i) k * (V4WTDU.ev s (w k)).val := by
          intro k
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simp_rw [h2]
        exact Fintype.sum_equiv (σ g)⁻¹
          (fun k => h_weyl.val ((σ g)⁻¹ i) ((σ g)⁻¹ k) * (V4WTDU.ev s (w ((σ g)⁻¹ k))).val *
            h_weyl.inv ((σ g)⁻¹ k) ((σ g)⁻¹ j))
          (fun k => h_weyl.val ((σ g)⁻¹ i) k * (V4WTDU.ev s (w k)).val *
            h_weyl.inv k ((σ g)⁻¹ j)) (fun _ => rfl)
      rw [hmul_entry, hconj_s, V4WTDU.T, V4WTDU.T, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        congr 1
        have hws : V4WTDU.ev (fun k => s k / V4WTDU.ev s d.1 ^ d.2 k) (w ((σ g)⁻¹ i)) =
            V4WTDU.ev s (w ((σ g)⁻¹ i)) / V4WTDU.ev s d.1 ^ V4WTDU.pair (w ((σ g)⁻¹ i)) d.2 := by
          simp only [V4WTDU.ev, div_zpow, Finset.prod_div_distrib, ← zpow_mul,
            V4WTDU.pair, mul_comm (d.2 _) (w _ _), prod_zpow_sum967]
        have hwt : V4WTDU.ev (fun k => t k / V4WTDU.ev t (a g d.1) ^ (R g d.2) k) (w i) =
            V4WTDU.ev t (w i) / V4WTDU.ev t (a g d.1) ^ V4WTDU.pair (w i) (R g d.2) := by
          simp only [V4WTDU.ev, div_zpow, Finset.prod_div_distrib, ← zpow_mul,
            V4WTDU.pair, mul_comm ((R g d.2) _) (w i _), prod_zpow_sum967]
        rw [hws, hwt, hs_ev, hs_ev]
        have hwi : a g (w ((σ g)⁻¹ i)) = w i := by
          change a_lin g (w ((σ g)⁻¹ i)) = w i
          rw [ha_lin g ((σ g)⁻¹ i), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        have hpr : V4WTDU.pair (w i) (R g d.2) = V4WTDU.pair (w ((σ g)⁻¹ i)) d.2 := by
          rw [← hwi, hpair_aR]
        rw [hwi, hpr]
      · have _ : (σ g)⁻¹ i ≠ (σ g)⁻¹ j := fun h => hij ((σ g)⁻¹.injective h)
        simp [hij]
  exact ⟨a, R, fun g i => ha_lin g i, hpair_aR, hpair_w, hroot_perm⟩
end
end V4ICCDL

namespace LiuGlobalTransfer
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
theorem rhoStable : (by
  classical
  exact
    ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    let c:=fun x:B=>∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom:={g:Γ | ∀ x,c x→ g x=x}
    let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val * (Matrix.of fun i j =>
      g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
    let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
    let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    p≠l→ 0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ model k L u (D.image Prod.swap) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    ∀ g i, (∑ d ∈ pos, pair d.1 (u (τ g i))) = ∑ d ∈ pos, pair d.1 (u i)) := by
  classical
  intro p l n r hp hl F k hf alg ff nk ak ak' ic ι I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn heq gm lm hr op fx eq g i
  obtain ⟨a,R,ha,hp',hw,hd⟩ := V4ICCDL.action967 w D G σ gm (fun g => (eq g).2.1)
  have sepw (x y : X) (he : ∀ i, pair (w i) x = pair (w i) y) : x = y := by
    funext j
    obtain ⟨e,he'⟩ := gm.2.2.2.1 (Pi.single j 1)
    have H (t : X) : t j = ∑ i, e i * pair (w i) t := by
      calc
        t j = ∑ k, (Pi.single j (1 : ℤ) : X) k * t k := by simp [Pi.single_apply]
        _ = _ := by
          simp only [he', Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [pair, Finset.mul_sum, mul_assoc]
    exact (H x).trans ((Finset.sum_congr rfl (fun i _ => congrArg (e i * ·) (he i))).trans (H y).symm)
  have hrh (g : Γ) : R g h = h := by
    apply sepw
    intro j
    obtain ⟨k,rfl⟩ := (σ g).surjective j
    exact (hw g k h).trans (fx g k).symm
  have hru : R g (u i) = u (τ g i) := by
    apply sepw
    intro j
    obtain ⟨k,rfl⟩ := (σ g).surjective j
    exact (hw g k (u i)).trans ((eq g).2.2.2.1 k i).symm
  have step (g : Γ) (x : X × X) (hx : x ∈ pos) : (a g x.1, R g x.2) ∈ pos := by
    have hx' := Finset.mem_filter.mp hx
    have hh := hp' g x.1 h
    rw [hrh] at hh
    exact Finset.mem_filter.mpr ⟨hd g _ hx'.1, show 0 < pair (a g x.1) h from lt_of_lt_of_eq hx'.2 hh.symm⟩
  symm
  refine Finset.sum_bij (fun x _ => (a g x.1,R g x.2)) (step g) ?_ ?_ ?_
  · intro x _ y _ he
    exact Prod.ext ((a g).injective (congrArg Prod.fst he)) ((R g).injective (congrArg Prod.snd he))
  · intro x hx
    refine ⟨_,step g⁻¹ x hx,?_⟩
    simp [map_inv]
  · intro x _
    rw [← hru]
    exact (hp' g x.1 (u i)).symm

#print axioms V4ICCDL.action967
#print axioms rhoStable
end LiuGlobalTransfer
