-- Adapted from community proof Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.CenterTorus.
-- Source revision 5e523a54c5ddaa4a4edeeb699cae2b2a4b769e27, original SHA256 067dd489753c0d935ea857a3c1c5023a080829b95de5fad54213152bfb74b1de.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.CenterChar
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridges.V4InnerSeparableEnvelopeBases
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent

namespace V4ICCDL
noncomputable section

open Filter Topology MvPolynomial
open scoped BigOperators Classical

/-!
Galois action on torus weights/cocharacters and inner-form center
diagonalization for `V4InnerCenterCompactDegreeLattice`.

Provides:
1. `V4ICCDL.torusWeightAction`: constructs `a : Gal ->* (X ≃ₗ[ℤ] X)` with
   `a g (w i) = w (σ g i)` and its dual `R : Gal ->* (X ≃ₗ[ℤ] X)` preserving
   `Z_X = {e | ∀ d ∈ D, pair d.1 e = 0}`, solely from `md B G w D` and
   `σ`-stability of `G`.
2. `V4ICCDL.innerForm_comm_all_G`: using `V4InnerSeparableEnvelopeBases` and
   `EnvB.spans` in `c`-coordinates, proves that any matrix in `M_n(E v)`
   commuting with all of `G(E v) ∩ lc d v` commutes with `inc v g` for every
   `g ∈ G` (at every place `v`, including ramified and anisotropic inner forms).
3. `V4ICCDL.center_diag_and_roots`: proves every `a' ∈ G(E v)` commuting with
   `inc v g` for all `g ∈ G` satisfies `a'.val = T w t_v` for a unique
   `t_v : Fin r → (E v)ˣ` with `(ev t_v d.1) ^ 2 = 1` for all `d ∈ D`, and
   commutes with every `j` satisfying `eqs j`.
4. `V4ICCDL.center_mem_untwisted_loc`: proves that if `a' ∈ G(E v) ∩ lc d v`
   commutes with `inc v g` for all `g ∈ G`, then `a' ∈ lc (fun _ => 1) v`.
-/

section WeightAction

/-- Evaluation of torus characters `ev t x = ∏ j, t j ^ x j` is separating over any
algebraically closed field `B`. -/
lemma ev_eq_imp_eq {r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    {x y : Fin r → ℤ}
    (h : ∀ t : Fin r → Bˣ, V4WTDU.ev t x = V4WTDU.ev t y) : x = y := by
  ext k
  apply LiuWeyl.WY.zpow_eq_ext (k := B)
  intro s
  let t : Fin r → Bˣ := fun j => if j = k then s else 1
  have ht := congrArg Units.val (h t)
  simp only [V4WTDU.ev, t] at ht
  have hev (z : Fin r → ℤ) : (∏ j : Fin r, (if j = k then s else 1) ^ z j).val = s.val ^ z k := by
    have hprod : (∏ j : Fin r, (if j = k then s else 1) ^ z j) = s ^ z k := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hprod, Units.val_zpow_eq_zpow_val]
  rw [hev x, hev y] at ht
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  exact ht

private lemma prod_zpow_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι) (a : G) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ f i) = a ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

set_option maxHeartbeats 1600000 in
/-- Extract the linear weight action `a : Γ →* (X ≃ₗ[ℤ] X)` with `a g (w i) = w (σ g i)`
and its transpose `R : Γ →* (X ≃ₗ[ℤ] X)` with `pair (w (σ g i)) (R g e) = pair (w i) e`
preserving `Z_X = {e | ∀ d ∈ D, pair d.1 e = 0}`. -/
theorem torusWeightAction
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
      (∀ g e, (∀ d ∈ D, V4WTDU.pair d.1 e = 0) → ∀ d ∈ D, V4WTDU.pair d.1 (R g e) = 0) := by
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
          rw [prod_zpow_sum]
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
      rw [prod_zpow_sum]
    have hfw : V4WTDU.ev t (f (w i)) = V4WTDU.ev t' (w i) := by
      simp only [V4WTDU.ev, ht'_eq, f, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [← Finset.prod_zpow]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [← zpow_mul, mul_comm (u _ j) (w i _)]
      rw [prod_zpow_sum]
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
        rw [prod_zpow_sum]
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
            V4WTDU.pair, mul_comm (d.2 _) (w _ _), prod_zpow_sum]
        have hwt : V4WTDU.ev (fun k => t k / V4WTDU.ev t (a g d.1) ^ (R g d.2) k) (w i) =
            V4WTDU.ev t (w i) / V4WTDU.ev t (a g d.1) ^ V4WTDU.pair (w i) (R g d.2) := by
          simp only [V4WTDU.ev, div_zpow, Finset.prod_div_distrib, ← zpow_mul,
            V4WTDU.pair, mul_comm ((R g d.2) _) (w i _), prod_zpow_sum]
        rw [hws, hwt, hs_ev, hs_ev]
        have hwi : a g (w ((σ g)⁻¹ i)) = w i := by
          change a_lin g (w ((σ g)⁻¹ i)) = w i
          rw [ha_lin g ((σ g)⁻¹ i), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        have hpr : V4WTDU.pair (w i) (R g d.2) = V4WTDU.pair (w ((σ g)⁻¹ i)) d.2 := by
          rw [← hwi, hpair_aR]
        rw [hwi, hpr]
      · have _ : (σ g)⁻¹ i ≠ (σ g)⁻¹ j := fun h => hij ((σ g)⁻¹.injective h)
        simp [hij]
  refine ⟨a, R, fun g i => ha_lin g i, hpair_aR, hpair_w, fun g e he d hd => ?_⟩
  have hd' : (a g⁻¹ d.1, R g⁻¹ d.2) ∈ D := hroot_perm g⁻¹ d hd
  have h0 := he _ hd'
  have heq : V4WTDU.pair (a g⁻¹ d.1) e = V4WTDU.pair d.1 (R g e) := by
    have h1 := hpair_aR g⁻¹ d.1 (R g e)
    have hinv : R g⁻¹ (R g e) = e := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hinv] at h1
    exact h1
  rw [← heq]
  exact h0

end WeightAction

section InnerCentralizer

open EnvB TMA

private lemma aeval_comp {K T₁ T₂ : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    (u : T₂ → A) (Φ : T₁ → R T₂ K) (f : R T₁ K) :
    aeval u (aeval Φ f) = aeval (fun i => aeval u (Φ i)) f := by
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp

/-- Pull back a retraction `P` on `Y₁` along polynomial maps `(Φ, Ψ)` with
`aeval Φ (Ψ j) = X j` onto `Y₂`. -/
lemma pullRetr {K T₁ T₂ : Type} [Field K]
    {Y₁ : Set (T₁ → K)} {Y₂ : Set (T₂ → K)}
    (Φ : T₁ → R T₂ K) (Ψ : T₂ → R T₁ K)
    (hΦ : ∀ u ∈ Y₂, (fun i => aeval u (Φ i)) ∈ Y₁)
    (hΨ : ∀ x ∈ Y₁, (fun j => aeval x (Ψ j)) ∈ Y₂)
    (hΨΦ : ∀ j : T₂, aeval Φ (Ψ j) = X j)
    {P : T₁ → R T₁ K} (hP : Retr (vanI Y₁) P) :
    Retr (vanI Y₂) (fun j => aeval Φ (aeval P (Ψ j))) := by
  have hpullI : ∀ f ∈ vanI Y₁, aeval Φ f ∈ vanI Y₂ := by
    intro f hf
    rw [EnvB.memV]
    intro u hu
    rw [aeval_comp]
    exact EnvB.memV.mp hf _ (hΦ u hu)
  have hpushI : ∀ g ∈ vanI Y₂, aeval Ψ g ∈ vanI Y₁ := by
    intro g hg
    rw [EnvB.memV]
    intro x hx
    rw [aeval_comp]
    exact EnvB.memV.mp hg _ (hΨ x hx)
  refine ⟨fun j => ?_, fun g hg => ?_⟩
  · have hsub : aeval Φ (aeval P (Ψ j)) - X j = aeval Φ (aeval P (Ψ j) - Ψ j) := by
      rw [map_sub, hΨΦ j]
    rw [hsub]
    exact hpullI _ (EnvB.corr hP.1 (Ψ j))
  · have hcomp : aeval (fun j => aeval Φ (aeval P (Ψ j))) g =
        aeval Φ (aeval P (aeval Ψ g)) := by
      symm
      rw [aeval_comp, aeval_comp]
      exact congrArg (fun h => aeval h g) (funext fun j => (aeval_comp Φ P (Ψ j)).symm)
    rw [hcomp]
    have hmul : aeval P (aeval Ψ g) ∈ vanI Y₁ * vanI Y₁ := hP.2 _ (hpushI g hg)
    have hmap : Ideal.map (aeval Φ).toRingHom (vanI Y₁ * vanI Y₁) ≤ vanI Y₂ * vanI Y₂ := by
      rw [Ideal.map_mul]
      have hle : Ideal.map (aeval Φ).toRingHom (vanI Y₁) ≤ vanI Y₂ :=
        Ideal.map_le_iff_le_comap.mpr fun _ hf => hpullI _ hf
      exact Ideal.mul_mono hle hle
    exact hmap (Ideal.mem_map_of_mem _ hmul)

private lemma aeval_C_mul_X {K T A : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]
    (u : T → A) (c : K) (t : T) :
    aeval u (C c * X t) = algebraMap K A c * u t := by
  rw [map_mul, aeval_C, aeval_X]

/-- Separability of polynomial coefficients is preserved under `aeval` by separable polynomials. -/
lemma coeff_mem_subring_aeval {K T₁ T₂ : Type} [Field K] (S : Subring K)
    {Φ : T₁ → R T₂ K} (hΦ : ∀ i m, (Φ i).coeff m ∈ S)
    {f : R T₁ K} (hf : ∀ m, f.coeff m ∈ S) :
    ∀ m, (aeval Φ f).coeff m ∈ S := by
  let liftP : ∀ {T : Type} (p : MvPolynomial T K), (∀ m, p.coeff m ∈ S) → MvPolynomial T S := fun p hp =>
    ∑ d ∈ p.support, MvPolynomial.monomial d (⟨p.coeff d, hp d⟩ : S)
  have hlift_map : ∀ {T : Type} (p : MvPolynomial T K) (hp : ∀ m, p.coeff m ∈ S),
      MvPolynomial.map S.subtype (liftP p hp) = p := by
    intro T p hp
    change MvPolynomial.map S.subtype (∑ d ∈ p.support, MvPolynomial.monomial d (⟨p.coeff d, hp d⟩ : S)) = p
    rw [map_sum]
    simp_rw [MvPolynomial.map_monomial]
    exact p.as_sum.symm
  let fS : MvPolynomial T₁ S := liftP f hf
  let ΦS : T₁ → MvPolynomial T₂ S := fun i => liftP (Φ i) (hΦ i)
  let resS : MvPolynomial T₂ S := MvPolynomial.eval₂ MvPolynomial.C ΦS fS
  have hres_eq : MvPolynomial.map S.subtype resS = aeval Φ f := by
    rw [← hlift_map f hf, aeval_def, MvPolynomial.eval₂_map]
    change MvPolynomial.map S.subtype (MvPolynomial.eval₂ MvPolynomial.C ΦS fS) =
      MvPolynomial.eval₂ ((algebraMap K (MvPolynomial T₂ K)).comp S.subtype) Φ fS
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext s; simp
    · funext i; exact hlift_map (Φ i) (hΦ i)
  intro m
  rw [← hres_eq, MvPolynomial.coeff_map]
  exact (resS.coeff m).property

set_option maxHeartbeats 3600000 in
/-- At any place `v`, any matrix `a'` in `M_n(E v)` commuting with every matrix in
`G(E v) ∩ lc d v` commutes with `inc v g.val` for every `g ∈ G`. -/
theorem innerForm_comm_all_G
    (p n : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hG : ∀ g, g ∈ G ↔ ∀ f ∈ S,
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (V4WTDU.cd g.val g.inv) f = 0)
    (hprime : ∀ f h : MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F),
      (∀ g ∈ G, MvPolynomial.eval (V4WTDU.cd g.val g.inv) (f * h) = 0) →
      (∀ g ∈ G, MvPolynomial.eval (V4WTDU.cd g.val g.inv) f = 0) ∨
      (∀ g ∈ G, MvPolynomial.eval (V4WTDU.cd g.val g.inv) h = 0))
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hs : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hl : IsLocallyConstant d)
    (hsep : ∀ g x, x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F (((d g).val.val * (Matrix.of fun a b =>
        g (x.val (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv) i j))
    (hact : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val * (Matrix.of fun a' b' =>
        h (x.val (σ h⁻¹ a') (σ h⁻¹ b'))) * (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (hV : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (a' : Matrix (Fin n) (Fin n) (V v).valuation.Completion)
    (hcomm : ∀ x : (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ,
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
        (V4WTDU.cd x.val x.inv) f = 0) →
      x.val ∈ closure {m : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
        ∃ b, ((∀ i j, IsSeparable F (b i j)) ∧
          ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
            (d g).val.val * (Matrix.of fun i j => g (b (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv = b) ∧
        ∀ i j, m i j = (↑(WithVal.toVal (V v).valuation (b i j)) : (V v).valuation.Completion)} →
      x.val * a' = a' * x.val) :
    ∀ g ∈ G, ((coeV (V v)).mapMatrix g.val) * a' = a' * ((coeV (V v)).mapMatrix g.val) := by
  classical
  letI : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  haveI : Infinite F := Infinite.of_injective _
    ((algebraMap (RatFunc (ZMod p)) F).injective.comp (RatFunc.algebraMap_injective (ZMod p)))
  haveI : (vanI (pts G)).IsPrime := primeI hprime
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let Ev := (V v).valuation.Completion
  letI : Algebra B Ev := (coeV (V v)).toAlgebra
  -- Step 1: Extract the `d`-fixed envelope basis `c : Fin m₀ → M B` with entries in finite Galois `L₀`
  have hEnv := Conjectures.LanglandsBridges.V4InnerSeparableEnvelopeBases p n F S G d V σ
    hn hG hprime ho hs hl hsep hact hV
  obtain ⟨_, _, m₀, L₀, _b, c, hm₀_pos, _, hL₀_fd, hL₀_gal, _, hside_c, _, _, _, _⟩ := hEnv
  obtain ⟨hc_ind, hc_span, hc_fix_L, hc_rat_iff, hc_local, _⟩ := hside_c
  -- Step 2: Construct `L₀`-valued dual matrices `l_mat : Fin m₀ → Matrix (Fin n) (Fin n) L₀`
  -- so `∑ a b, (l_mat k a b : B) * (c i a b) = if k = i then 1 else 0`
  let cL : Fin m₀ → Matrix (Fin n) (Fin n) L₀ := fun i a b => ⟨c i a b, (hc_fix_L i).2 a b⟩
  have hcL_ind : LinearIndependent L₀ cL := by
    rw [Fintype.linearIndependent_iff]
    intro u hu
    have hB : ∑ i : Fin m₀, (u i : B) • c i = 0 := by
      ext a b
      have hab := congrArg (fun M : Matrix (Fin n) (Fin n) L₀ => (M a b : B)) hu
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hab ⊢
      simpa [cL] using hab
    have h0 := Fintype.linearIndependent_iff.mp hc_ind (fun i => (u i : B)) hB
    intro i; exact Subtype.ext (h0 i)
  let combL : (Fin m₀ → L₀) →ₗ[L₀] Matrix (Fin n) (Fin n) L₀ :=
    Fintype.linearCombination L₀ cL
  have hcombL_inj : Function.Injective combL :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hcL_ind
  obtain ⟨retL, hretL⟩ := combL.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hcombL_inj)
  let lMat : Fin m₀ → Matrix (Fin n) (Fin n) L₀ :=
    fun k => Matrix.of fun a b => retL (Matrix.single a b 1) k
  have hret_eval : ∀ (M : Matrix (Fin n) (Fin n) L₀) (k : Fin m₀),
      retL M k = ∑ a : Fin n, ∑ b : Fin n, lMat k a b * M a b := by
    intro M k
    have hM : M = ∑ a : Fin n, ∑ b : Fin n, M a b • Matrix.single a b (1 : L₀) := by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using M.matrix_eq_sum_single
    conv_lhs => rw [hM, map_sum]
    simp only [Finset.sum_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [lMat, mul_comm]
  have hdual_L : ∀ k i : Fin m₀,
      (∑ a : Fin n, ∑ b : Fin n, (lMat k a b : B) * c i a b) = if k = i then 1 else 0 := by
    intro k i
    have h1 : retL (combL (Pi.single i (1 : L₀))) = Pi.single i (1 : L₀) :=
      LinearMap.congr_fun hretL (Pi.single i (1 : L₀))
    have hcomb : combL (Pi.single i (1 : L₀)) = cL i := by
      simp [combL, Fintype.linearCombination_apply]
    rw [hcomb] at h1
    have h2 := congrArg (fun f : Fin m₀ → L₀ => (f k : B)) h1
    rw [hret_eval (cL i) k] at h2
    have hsum_coe : ((∑ a : Fin n, ∑ b : Fin n, lMat k a b * cL i a b : L₀) : B) =
        ∑ a : Fin n, ∑ b : Fin n, (lMat k a b : B) * c i a b := by
      change L₀.val (∑ a : Fin n, ∑ b : Fin n, lMat k a b * cL i a b) = _
      simp only [map_sum, map_mul]; rfl
    rw [hsum_coe] at h2
    rw [h2]
    simp only [Pi.single_apply, eq_comm]
    split_ifs <;> simp
  -- Step 3: Clear denominators of `u₁` (the `F`-coordinates of `1 ∈ G`) at place `v` via `α ∈ Fˣ`
  have h1_alg : (1 : Matrix (Fin n) (Fin n) B) ∈ Submodule.span B (Set.range c) := by
    rw [hc_span]; exact Submodule.subset_span ⟨(1 : G), rfl⟩
  have h1_desc : ((∀ i j, IsSeparable F ((1 : Matrix (Fin n) (Fin n) B) i j)) ∧
      ∀ g : Γ, (d g).val.val * (Matrix.of fun i j => g ((1 : Matrix (Fin n) (Fin n) B) (σ g⁻¹ i) (σ g⁻¹ j))) *
        (d g).val.inv = (1 : Matrix (Fin n) (Fin n) B)) := by
    refine ⟨fun i j => by
      rw [Matrix.one_apply, ← mem_separableClosure_iff]
      split_ifs
      · exact one_mem _
      · exact zero_mem _,
      fun g => ?_⟩
    have hmat : (Matrix.of fun i j => g ((1 : Matrix (Fin n) (Fin n) B) (σ g⁻¹ i) (σ g⁻¹ j))) = 1 := by
      ext i j
      simp only [Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : σ g⁻¹ i ≠ σ g⁻¹ j := fun h => hij ((σ g⁻¹).injective h)
        simp [hij, hne]
    rw [hmat, mul_one, (d g).val.val_inv]
  obtain ⟨u1F, hu1F⟩ := (hc_rat_iff 1 (by rw [← hc_span]; exact h1_alg)).mp h1_desc
  obtain ⟨π_f, hπ_ne, _, hπ_tend⟩ := EnvB.uniform v (V v) (hV v)
  -- Pick `α : Fˣ` so `α * u1F i ∈ v.val` for all `i : Fin m₀`
  have hex_α : ∃ α : Fˣ, ∀ i : Fin m₀, (algebraMap F B (α.val * u1F i)) ∈ EnvB.wRing Ev := by
    have hev : ∀ᶠ k : ℕ in atTop, ∀ i : Fin m₀,
        (coeV (V v)) (algebraMap F B (π_f ^ k * u1F i)) ∈ (Valued.v (R := Ev)).valuationSubring := by
      apply eventually_all.mpr
      intro i
      have ht0 := hπ_tend.mul_const ((coeV (V v)) (algebraMap F B (u1F i)))
      rw [zero_mul] at ht0
      have ht : Tendsto (fun k : ℕ => (coeV (V v)) (algebraMap F B (π_f ^ k * u1F i))) atTop (𝓝 0) := by
        convert ht0 using 1
        ext k
        rw [map_mul, map_mul, map_pow, map_pow]
        rfl
      exact ht.eventually ((Valued.isOpen_valuationSubring Ev).eventually_mem (zero_mem _))
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨Units.mk0 (π_f ^ k) (pow_ne_zero k hπ_ne), fun i => hk i⟩
  obtain ⟨α, hα_int⟩ := hex_α
  -- Step 4: Set up scaled coordinate chart `T₀ = Bool × Fin m₀`
  -- `Φ_c u` gives `(α⁻¹ * ∑ u(true,i) c_i, α⁻¹ * ∑ u(false,i) c_i)`
  let T₀ := Bool × Fin m₀
  let αB : B := algebraMap F B α.val
  let αBinv : B := algebraMap F B α.inv
  have hα_mul : αB * αBinv = 1 := by rw [← map_mul, α.val_inv, map_one]
  have hα_mul' : αBinv * αB = 1 := by rw [mul_comm, hα_mul]
  let Φ : V4WTDU.Z n → R T₀ B := fun z =>
    ∑ i : Fin m₀, C (αBinv * c i z.2.1 z.2.2) * X (z.1, i)
  let Ψ : T₀ → R (V4WTDU.Z n) B := fun t =>
    ∑ a : Fin n, ∑ b : Fin n, C (αB * (lMat t.2 a b : B)) * X (t.1, a, b)
  have hΨΦ : ∀ t : T₀, aeval Φ (Ψ t) = X t := by
    intro ⟨b₀, k⟩
    simp only [Ψ, map_sum, aeval_C_mul_X, Φ, Finset.mul_sum, ← MvPolynomial.C_eq_algebraMap]
    have hswap : (∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin m₀,
        C (αB * (lMat k x y : B)) * (C (αBinv * c i x y) * X (b₀, i))) =
        ∑ i : Fin m₀, C (∑ x : Fin n, ∑ y : Fin n, (lMat k x y : B) * c i x y) * X (b₀, i) := by
      trans (∑ x : Fin n, ∑ i : Fin m₀, ∑ y : Fin n,
          C (αB * (lMat k x y : B)) * (C (αBinv * c i x y) * X (b₀, i)))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_assoc, ← map_mul]
      congr 2
      calc
        αB * (lMat k x y : B) * (αBinv * c i x y) = (αB * αBinv) * ((lMat k x y : B) * c i x y) := by ring
        _ = (lMat k x y : B) * c i x y := by rw [hα_mul, one_mul]
    rw [hswap]
    simp_rw [hdual_L k]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  -- Define `Y₂ ⊆ (T₀ → B)` as the image of `pts G` under `Ψ`
  let evalΦ (u : T₀ → B) : V4WTDU.Z n → B := fun z => aeval u (Φ z)
  let evalΨ (x : V4WTDU.Z n → B) : T₀ → B := fun t => aeval x (Ψ t)
  let Y₂ : Set (T₀ → B) := evalΨ '' pts G
  have hΦΨ_on_alg : ∀ (x : V4WTDU.Z n → B),
      EnvB.mat x true ∈ Submodule.span B (Set.range c) →
      EnvB.mat x false ∈ Submodule.span B (Set.range c) →
      evalΦ (evalΨ x) = x := by
    intro x htr hfl
    obtain ⟨ut, hut⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp htr
    obtain ⟨uf, huf⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hfl
    have hcoeff : ∀ (b₀ : Bool) (k : Fin m₀),
        evalΨ x (b₀, k) = αB * (if b₀ then ut k else uf k) := by
      intro b₀ k
      simp only [evalΨ, Ψ, map_sum, map_mul, aeval_C, aeval_X]
      have hmat_b : ∀ a b : Fin n, x (b₀, a, b) = ∑ i : Fin m₀, (if b₀ then ut i else uf i) * c i a b := by
        intro a b
        cases b₀
        · have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) huf.symm
          simpa [EnvB.mat, Matrix.sum_apply, Matrix.smul_apply] using h1
        · have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) hut.symm
          simpa [EnvB.mat, Matrix.sum_apply, Matrix.smul_apply] using h1
      simp_rw [hmat_b]
      trans (∑ i : Fin m₀, αB * (if b₀ then ut i else uf i) *
          (∑ a : Fin n, ∑ b : Fin n, (lMat k a b : B) * c i a b))
      · simp only [Finset.mul_sum]
        trans (∑ a : Fin n, ∑ i : Fin m₀, ∑ b : Fin n,
            αB * (lMat k a b : B) * ((if b₀ then ut i else uf i) * c i a b))
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hdual_L k]
      rw [Finset.sum_eq_single k]
      · simp only [ite_true, mul_one]
      · intro i _ hik
        have hki : k ≠ i := Ne.symm hik
        simp only [hki, ite_false, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    funext ⟨b₀, a, b⟩
    simp only [evalΦ, Φ, map_sum, map_mul, aeval_C, aeval_X, hcoeff]
    have hsum : (∑ i : Fin m₀, αBinv * c i a b * (αB * (if b₀ then ut i else uf i))) =
        ∑ i : Fin m₀, (if b₀ then ut i else uf i) * c i a b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        αBinv * c i a b * (αB * (if b₀ then ut i else uf i))
            = (αBinv * αB) * ((if b₀ then ut i else uf i) * c i a b) := by ring
        _ = (if b₀ then ut i else uf i) * c i a b := by rw [hα_mul', one_mul]
    change (∑ i : Fin m₀, αBinv * c i a b * (αB * (if b₀ then ut i else uf i))) = _
    rw [hsum]
    cases b₀
    · have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) huf
      simpa [EnvB.mat, Matrix.sum_apply, Matrix.smul_apply] using h1
    · have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) hut
      simpa [EnvB.mat, Matrix.sum_apply, Matrix.smul_apply] using h1
  have hΦ_maps : ∀ u ∈ Y₂, evalΦ u ∈ pts G := by
    rintro _ ⟨x, ⟨g, hgG, rfl⟩, rfl⟩
    have htr : EnvB.mat (ICv.coord g) true ∈ Submodule.span B (Set.range c) := by
      rw [hc_span]; exact Submodule.subset_span ⟨⟨g, hgG⟩, rfl⟩
    have hfl : EnvB.mat (ICv.coord g) false ∈ Submodule.span B (Set.range c) := by
      rw [hc_span]; exact Submodule.subset_span ⟨⟨g⁻¹, G.inv_mem hgG⟩, rfl⟩
    rw [hΦΨ_on_alg _ htr hfl]
    exact ⟨g, hgG, rfl⟩
  have hΨ_maps : ∀ x ∈ pts G, evalΨ x ∈ Y₂ := fun x hx => ⟨x, hx, rfl⟩
  -- `vanI Y₂` is prime (pullback of prime `vanI (pts G)`)
  haveI hprimeY₂ : (vanI Y₂).IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R T₀ B) ∈ vanI Y₂ := by rw [htop]; trivial
      have h0 := EnvB.memV.mp h1 (evalΨ (ICv.coord 1)) (hΨ_maps _ ⟨1, G.one_mem, rfl⟩)
      rw [map_one] at h0
      exact one_ne_zero h0
    · intro f₁ f₂ hmul
      have hmul' : aeval Ψ f₁ * aeval Ψ f₂ ∈ vanI (pts G) := by
        rw [← map_mul, EnvB.memV]
        intro x hx
        rw [aeval_comp]
        exact EnvB.memV.mp hmul _ (hΨ_maps x hx)
      rcases (inferInstance : (vanI (pts G)).IsPrime).mem_or_mem hmul' with h1 | h2
      · left; rw [EnvB.memV]; intro u hu
        have hcomp : aeval u f₁ = aeval (evalΦ u) (aeval Ψ f₁) := by
          rw [aeval_comp]
          have h1' : (fun t => aeval (evalΦ u) (Ψ t)) = u := by
            funext t
            change aeval (fun z => aeval u (Φ z)) (Ψ t) = u t
            rw [← aeval_comp, hΨΦ t, aeval_X]
          rw [h1']
        rw [hcomp]
        exact EnvB.memV.mp h1 _ (hΦ_maps u hu)
      · right; rw [EnvB.memV]; intro u hu
        have hcomp : aeval u f₂ = aeval (evalΦ u) (aeval Ψ f₂) := by
          rw [aeval_comp]
          have h1' : (fun t => aeval (evalΦ u) (Ψ t)) = u := by
            funext t
            change aeval (fun z => aeval u (Φ z)) (Ψ t) = u t
            rw [← aeval_comp, hΨΦ t, aeval_X]
          rw [h1']
        rw [hcomp]
        exact EnvB.memV.mp h2 _ (hΦ_maps u hu)
  -- Step 5: Pull back `EnvB.frobRet` to `Y₂` and average over `Γ` to get an `F`-rational retraction `P_F`
  have hG' : ∀ x, x ∈ G ↔ ICv.good S x := hG
  obtain ⟨P₀, hP₀⟩ := EnvB.retG hG'
  obtain ⟨Q₀, hQ₀, hQ₀_sep⟩ := EnvB.frobRet p hG' hP₀
  let Q_Y : T₀ → R T₀ B := fun t => aeval Φ (aeval Q₀ (Ψ t))
  have hQY_ret : Retr (vanI Y₂) Q_Y := pullRetr Φ Ψ hΦ_maps hΨ_maps hΨΦ hQ₀
  -- Every coefficient of `Q_Y t` is in `sc F` (since `Φ, Ψ, Q₀` have coefficients in `sc F`)
  have hα_sep : αB ∈ EnvB.sc F := IntermediateField.algebraMap_mem (EnvB.sc F) α.val
  have hαinv_sep : αBinv ∈ EnvB.sc F := IntermediateField.algebraMap_mem (EnvB.sc F) α.inv
  have hL₀_sep : ∀ x : L₀, (x : B) ∈ EnvB.sc F := fun x => by
    have hs1 : IsSeparable F x := Algebra.IsSeparable.isSeparable F x
    have hmin : minpoly F (x : B) = minpoly F x := minpoly.algebraMap_eq L₀.val.injective x
    exact mem_separableClosure_iff.mpr (by rwa [IsSeparable, hmin])
  have hΦ_sep : ∀ z m, (Φ z).coeff m ∈ EnvB.sc F := by
    intro z m
    simp only [Φ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    refine (EnvB.sc F).sum_mem fun i _ => ?_
    split_ifs
    · rw [mul_one]
      exact (EnvB.sc F).mul_mem hαinv_sep (mem_separableClosure_iff.mpr ((hc_fix_L i).1.1 z.2.1 z.2.2))
    · rw [mul_zero]; exact (EnvB.sc F).zero_mem
  have hΨ_sep : ∀ t m, (Ψ t).coeff m ∈ EnvB.sc F := by
    intro t m
    simp only [Ψ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    refine (EnvB.sc F).sum_mem fun a _ => (EnvB.sc F).sum_mem fun b _ => ?_
    split_ifs
    · rw [mul_one]
      exact (EnvB.sc F).mul_mem hα_sep (hL₀_sep (lMat t.2 a b))
    · rw [mul_zero]; exact (EnvB.sc F).zero_mem
  have hQY_sep : ∀ t m, (Q_Y t).coeff m ∈ EnvB.sc F := fun t m =>
    coeff_mem_subring_aeval (EnvB.sc F).toSubring hΦ_sep
      (coeff_mem_subring_aeval (EnvB.sc F).toSubring hQ₀_sep (hΨ_sep t)) m
  -- `Y₂` is Galois-invariant under untwisted coordinate action `u ↦ g ∘ u`
  have hY₂_gal : ∀ g : Γ, ∀ u ∈ Y₂, EnvB.pt g.toRingEquiv 1 u ∈ Y₂ := by
    intro g u hu
    have hu_pts := hΦ_maps u hu
    obtain ⟨x, hxG, hx_eq⟩ := hu_pts
    -- Apply `tw (d g) g` to `x ∈ G`, obtaining `y ∈ G`
    obtain ⟨yG, hy_eq⟩ := EnvB.twisted hG' hs (fun γ => (d γ).property) g x hxG
    let y : (Matrix (Fin n) (Fin n) B)ˣ := yG.val
    have hyG : y ∈ G := yG.property
    have hy_val : y.val = (d g).val.val * (Matrix.of fun i j => g (x.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv := by
      rw [hy_eq, EnvB.tw, TMA.twist_eq, ← map_inv]
    have hy_inv : y.inv = (d g).val.val * (Matrix.of fun i j => g (x.inv (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv := by
      symm
      refine left_inv_eq_right_inv ?_ y.val_inv
      rw [hy_val]
      have hmid : (Matrix.of fun i j => g (x.inv (σ g⁻¹ i) (σ g⁻¹ j))) *
          (Matrix.of fun i j => g (x.val (σ g⁻¹ i) (σ g⁻¹ j))) = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← map_sum]
        have hsum := Fintype.sum_equiv (σ g⁻¹)
          (fun k => x.inv (σ g⁻¹ i) (σ g⁻¹ k) * x.val (σ g⁻¹ k) (σ g⁻¹ j))
          (fun k => x.inv (σ g⁻¹ i) k * x.val k (σ g⁻¹ j)) (fun _ => rfl)
        rw [hsum]
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (σ g⁻¹ i) (σ g⁻¹ j)) x.inv_val
        simp only [Matrix.mul_apply, Matrix.one_apply] at h1 ⊢
        rw [h1]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : σ g⁻¹ i ≠ σ g⁻¹ j := fun h => hij ((σ g⁻¹).injective h)
          simp [hij, hne]
      calc
        (d g).val.val * (Matrix.of fun i j => g (x.inv (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv *
            ((d g).val.val * (Matrix.of fun i j => g (x.val (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv)
            = (d g).val.val * ((Matrix.of fun i j => g (x.inv (σ g⁻¹ i) (σ g⁻¹ j))) *
              ((d g).val.inv * (d g).val.val) * (Matrix.of fun i j => g (x.val (σ g⁻¹ i) (σ g⁻¹ j)))) *
              (d g).val.inv := by simp only [mul_assoc]
        _ = (d g).val.val * 1 * (d g).val.inv := by rw [(d g).val.inv_val, mul_one, hmid]
        _ = 1 := by rw [mul_one, (d g).val.val_inv]
    -- Show `evalΦ (pt g 1 u) = ICv.coord y`
    have heval : evalΦ (EnvB.pt g.toRingEquiv 1 u) = ICv.coord y := by
      have htw_lin : ∀ (b₀ : Bool),
          (∑ i : Fin m₀, (αBinv * g (u (b₀, i))) • c i) =
          (d g).val.val * (Matrix.of fun a b => g ((∑ i : Fin m₀, (αBinv * u (b₀, i)) • c i) (σ g⁻¹ a) (σ g⁻¹ b))) *
            (d g).val.inv := by
        intro b₀
        have hfix_i : ∀ i : Fin m₀,
            (d g).val.val * (Matrix.of fun a b => g (c i (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv = c i :=
          fun i => (hc_fix_L i).1.2 g
        have hsum_tw :
            (Matrix.of fun a b => g ((∑ i : Fin m₀, (αBinv * u (b₀, i)) • c i) (σ g⁻¹ a) (σ g⁻¹ b))) =
            ∑ i : Fin m₀, (αBinv * g (u (b₀, i))) • (Matrix.of fun a b => g (c i (σ g⁻¹ a) (σ g⁻¹ b))) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            map_sum, map_mul, αBinv, g.commutes]
        rw [hsum_tw, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, hfix_i i]
      have hx_sum : ∀ (b₀ : Bool),
          (∑ i : Fin m₀, (αBinv * u (b₀, i)) • c i) = if b₀ then x.val else x.inv := by
        intro b₀
        ext a b
        have h1 := congrFun hx_eq (b₀, a, b)
        simp only [evalΦ, Φ, map_sum, aeval_C_mul_X, Algebra.algebraMap_self, RingHom.id_apply,
          ICv.coord] at h1
        cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact (Finset.sum_congr rfl fun i _ => by ring).trans h1.symm
        · simp only [↓reduceIte] at h1 ⊢
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact (Finset.sum_congr rfl fun i _ => by ring).trans h1.symm
      funext ⟨b₀, a, b⟩
      have htw' := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) (htw_lin b₀)
      rw [hx_sum b₀] at htw'
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at htw'
      cases b₀
      · simp only [Bool.false_eq_true, ↓reduceIte] at htw'
        change aeval (EnvB.pt g.toRingEquiv 1 u) (Φ (false, a, b)) = y.inv a b
        simp only [Φ, map_sum, aeval_C_mul_X, Algebra.algebraMap_self, RingHom.id_apply, EnvB.pt]
        rw [hy_inv, ← htw']
        refine Finset.sum_congr rfl fun i _ => ?_
        change αBinv * c i a b * g (u (false, i)) = αBinv * g (u (false, i)) * c i a b
        ring
      · simp only [↓reduceIte] at htw'
        change aeval (EnvB.pt g.toRingEquiv 1 u) (Φ (true, a, b)) = y.val a b
        simp only [Φ, map_sum, aeval_C_mul_X, Algebra.algebraMap_self, RingHom.id_apply, EnvB.pt]
        rw [hy_val, ← htw']
        refine Finset.sum_congr rfl fun i _ => ?_
        change αBinv * c i a b * g (u (true, i)) = αBinv * g (u (true, i)) * c i a b
        ring
    have hpt_eq : EnvB.pt g.toRingEquiv 1 u = evalΨ (ICv.coord y) := by
      rw [← heval]
      funext t
      change EnvB.pt g.toRingEquiv 1 u t = aeval (fun z => aeval (EnvB.pt g.toRingEquiv 1 u) (Φ z)) (Ψ t)
      rw [← aeval_comp, hΨΦ t, aeval_X]
    rw [hpt_eq]
    exact ⟨ICv.coord y, ⟨y, hyG, rfl⟩, rfl⟩
  -- Average `Q_Y` over a finite separable field `L₁` containing its coefficients to get `P_F` over `F`
  let U_coeff : Set B := ⋃ t : T₀, (Q_Y t).coeff '' ((Q_Y t).support : Set _)
  have hU_fin : U_coeff.Finite :=
    Set.finite_iUnion fun t => (Q_Y t).support.finite_toSet.image _
  have hU_sep : U_coeff ⊆ EnvB.sc F :=
    Set.iUnion_subset fun t => Set.image_subset_iff.mpr fun m _ => hQY_sep t m
  obtain ⟨L₁, hL₁_fd, hL₁_sep, hU_sub, _⟩ := EnvB.contain p ho U_coeff hU_fin hU_sep
  have hQY_in_L₁ : ∀ (t : T₀) m, (Q_Y t).coeff m ∈ L₁ := by
    intro t m
    by_cases h0 : (Q_Y t).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact hU_sub (Set.mem_iUnion.mpr ⟨t, m, mem_support_iff.mpr h0, rfl⟩)
  let W₁ := L₁ →ₐ[F] B
  letI : Fintype W₁ := inferInstanceAs (Fintype (L₁ →ₐ[F] B))
  choose lift₁ hlift₁ using RadA.lifts L₁
  obtain ⟨t_tr, ht_tr⟩ := Algebra.trace_surjective F L₁ 1
  have ht_sum : ∑ a : W₁, a t_tr = 1 := by
    have e := trace_eq_sum_embeddings (K := F) B (x := t_tr)
    rw [ht_tr, map_one] at e
    exact e.symm
  let Q_fam : W₁ → T₀ → R T₀ B := fun a => EnvB.actP (lift₁ a).toRingEquiv 1 Q_Y
  have hQ_fam_ret : ∀ a : W₁, Retr (vanI Y₂) (Q_fam a) := fun a =>
    EnvB.actRet (lift₁ a).toRingEquiv 1 (hY₂_gal (lift₁ a)) (hY₂_gal (lift₁ a)⁻¹) hQY_ret
  let P_F : T₀ → R T₀ B := EnvB.avgP (fun a : W₁ => a t_tr) Q_fam
  have hPF_ret : Retr (vanI Y₂) P_F := EnvB.avgRet (fun a : W₁ => a t_tr) Q_fam ht_sum hQ_fam_ret
  -- Define `V_F : Submodule F (T₀ → B)` = vectors with entries in `F`
  let V_F : Submodule F (T₀ → B) :=
    ⟨⟨⟨{u : T₀ → B | ∀ t : T₀, u t ∈ Set.range (algebraMap F B)},
      fun {u₁ u₂} h₁ h₂ t => by
        obtain ⟨a, ha⟩ := h₁ t; obtain ⟨b, hb⟩ := h₂ t
        exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩⟩,
      fun t => ⟨0, map_zero _⟩⟩,
      fun c {u} hu t => by
        obtain ⟨a, ha⟩ := hu t
        exact ⟨c * a, by rw [map_mul, ha]; exact (Algebra.smul_def c (u t)).symm⟩⟩
  have hVF_span : Submodule.span B (V_F : Set (T₀ → B)) = ⊤ := by
    apply top_unique
    intro u _
    have hu : u = ∑ t : T₀, u t • Pi.single t (1 : B) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    intro s
    by_cases hs' : s = t
    · subst hs'; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_apply, hs']⟩
  have hPF_pres : ∀ u ∈ V_F, EnvB.stepP P_F u ∈ V_F := by
    intro u hu t
    -- Show `stepP P_F u t` is separable and `Γ`-fixed, hence in `F`
    have hu_sep : ∀ s : T₀, IsSeparable F (u s) := fun s => by
      obtain ⟨c_s, hc_s⟩ := hu s; rw [← hc_s, ← mem_separableClosure_iff]
      exact IntermediateField.algebraMap_mem _ _
    have hu_fix : ∀ (g : Γ) (s : T₀), g (u s) = u s := fun g s => by
      obtain ⟨c_s, hc_s⟩ := hu s; rw [← hc_s]; exact g.commutes c_s
    have hact_eval : ∀ (g : Γ) (s : T₀),
        aeval u (EnvB.actP g.toRingEquiv 1 Q_Y s) = g (aeval u (Q_Y s)) := by
      intro g s
      have hpt : EnvB.pt g.toRingEquiv 1 u = u := by
        funext r; exact hu_fix g r
      have he := EnvB.actEval g.toRingEquiv 1 u (Q_Y s)
      rw [hpt] at he
      exact he
    have hval_eq : EnvB.stepP P_F u t = ∑ a : W₁, a t_tr * lift₁ a (aeval u (Q_Y t)) := by
      simp only [EnvB.stepP, P_F, EnvB.avgP, map_sum, map_mul, aeval_C, Q_fam]
      refine Finset.sum_congr rfl fun a _ => ?_
      change a t_tr * aeval u (EnvB.actP (lift₁ a).toRingEquiv 1 Q_Y t) = _
      rw [hact_eval (lift₁ a) t]
    have hg_sep : ∀ (g : Γ) (x : B), x ∈ EnvB.sc F → g x ∈ EnvB.sc F := fun g x hx => by
      have h1 : (g.restrictNormal (EnvB.sc F) ⟨x, hx⟩).val = g x :=
        AlgEquiv.restrictNormal_commutes g (EnvB.sc F) ⟨x, hx⟩
      rw [← h1]
      exact (g.restrictNormal (EnvB.sc F) ⟨x, hx⟩).property
    have hsep_val : IsSeparable F (EnvB.stepP P_F u t) := by
      rw [hval_eq, ← mem_separableClosure_iff]
      refine sum_mem fun a _ => mul_mem ?_ ?_
      · rw [← hlift₁ a t_tr]
        have hs1 : IsSeparable F t_tr := Algebra.IsSeparable.isSeparable F t_tr
        have hmin : minpoly F (t_tr : B) = minpoly F t_tr := minpoly.algebraMap_eq L₁.val.injective t_tr
        exact hg_sep (lift₁ a) t_tr.val (mem_separableClosure_iff.mpr (by rwa [IsSeparable, hmin]))
      · refine hg_sep (lift₁ a) _ ?_
        have h1 : aeval u (Q_Y t) ∈ EnvB.sc F := by
          rw [(Q_Y t).as_sum, map_sum]
          refine sum_mem fun m _ => ?_
          rw [MvPolynomial.aeval_monomial]
          exact mul_mem (hQY_sep t m) (prod_mem fun s _ =>
            pow_mem (mem_separableClosure_iff.mpr (hu_sep s)) _)
        exact h1
    have hfix_val : ∀ g : Γ, g (EnvB.stepP P_F u t) = EnvB.stepP P_F u t := by
      intro g
      rw [hval_eq, map_sum]
      let ePerm : W₁ ≃ W₁ := (AlgEquiv.refl : (↥L₁) ≃ₐ[F] (↥L₁)).arrowCongr g
      refine Fintype.sum_equiv ePerm _ _ fun a => ?_
      rw [map_mul]
      have h1 : ePerm a t_tr = g (a t_tr) := rfl
      have h2 : lift₁ (ePerm a) (aeval u (Q_Y t)) = g (lift₁ a (aeval u (Q_Y t))) := by
        have hQ_agree : ∀ (g₁ g₂ : Γ), (∀ z : L₁, g₁ z.val = g₂ z.val) →
            g₁ (aeval u (Q_Y t)) = g₂ (aeval u (Q_Y t)) := by
          intro g₁ g₂ h12
          rw [(Q_Y t).as_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [MvPolynomial.aeval_monomial, map_mul, map_mul]
          have hcm : g₁ ((Q_Y t).coeff m) = g₂ ((Q_Y t).coeff m) :=
            h12 ⟨(Q_Y t).coeff m, hQY_in_L₁ t m⟩
          change g₁ ((Q_Y t).coeff m) * g₁ (∏ s ∈ m.support, u s ^ m s) =
            g₂ ((Q_Y t).coeff m) * g₂ (∏ s ∈ m.support, u s ^ m s)
          rw [hcm, map_prod, map_prod]
          congr 1
          refine Finset.prod_congr rfl fun s _ => by rw [map_pow, map_pow, hu_fix g₁ s, hu_fix g₂ s]
        rw [← AlgEquiv.mul_apply]
        exact hQ_agree (lift₁ (ePerm a)) (g * lift₁ a) fun z => by
          rw [hlift₁ (ePerm a) z, AlgEquiv.mul_apply, hlift₁ a z]; rfl
      rw [h1, h2]
    exact TMA.rational hsep_val hfix_val
  -- Step 6: Apply `EnvB.spans` to `W := {w : T₀ → Ev | (α⁻¹ * ∑ w(true,i) inc(c_i)) commutes with a'}`
  let x1 : T₀ → B := fun t => algebraMap F B (α.val * u1F t.2)
  have hx1_V : x1 ∈ V_F := fun t => ⟨α.val * u1F t.2, rfl⟩
  have hx1_int : ∀ t : T₀, x1 t ∈ EnvB.wRing Ev := fun t => hα_int t.2
  have hx1_Y₂ : x1 ∈ Y₂ := by
    have hΦ1 : evalΦ x1 = ICv.coord (1 : (Matrix (Fin n) (Fin n) B)ˣ) := by
      funext ⟨b₀, i, j⟩
      simp only [evalΦ, Φ, map_sum, aeval_C_mul_X, Algebra.algebraMap_self, RingHom.id_apply, x1]
      have hterm : ∀ k : Fin m₀, αBinv * c k i j * algebraMap F B (α.val * u1F k) =
          algebraMap F B (u1F k) * c k i j := by
        intro k
        rw [map_mul]
        calc
          αBinv * c k i j * (αB * algebraMap F B (u1F k))
              = (αBinv * αB) * (algebraMap F B (u1F k) * c k i j) := by ring
          _ = algebraMap F B (u1F k) * c k i j := by rw [hα_mul', one_mul]
      simp_rw [hterm]
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) hu1F.symm
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
      cases b₀
      · change ∑ k : Fin m₀, algebraMap F B (u1F k) * c k i j = (1 : Matrix (Fin n) (Fin n) B) i j
        exact h1
      · change ∑ k : Fin m₀, algebraMap F B (u1F k) * c k i j = (1 : Matrix (Fin n) (Fin n) B) i j
        exact h1
    have hΨ1 : evalΨ (ICv.coord (1 : (Matrix (Fin n) (Fin n) B)ˣ)) = x1 := by
      rw [← hΦ1]
      funext t
      change aeval (fun z => aeval x1 (Φ z)) (Ψ t) = x1 t
      rw [← aeval_comp, hΨΦ t, aeval_X]
    rw [← hΨ1]
    exact ⟨ICv.coord 1, ⟨1, G.one_mem, rfl⟩, rfl⟩
  let matOf (w : T₀ → Ev) (b₀ : Bool) : Matrix (Fin n) (Fin n) Ev :=
    ∑ i : Fin m₀, (coeV (V v) αBinv * w (b₀, i)) • (coeV (V v)).mapMatrix (c i)
  let W_comm : Set (T₀ → Ev) := {w : T₀ → Ev | matOf w true * a' = a' * matOf w true}
  have hW_closed : IsClosed W_comm := by
    have hcont : Continuous (fun w : T₀ → Ev => matOf w true) := by
      have hsum : ∀ (S_i : Finset (Fin m₀)),
          Continuous (fun w : T₀ → Ev => ∑ i ∈ S_i, (coeV (V v) αBinv * w (true, i)) • (coeV (V v)).mapMatrix (c i)) := by
        intro S_i
        induction S_i using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert i S_i hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact ((continuous_const.mul (continuous_apply (true, i))).smul continuous_const).add ih
      exact hsum Finset.univ
    exact isClosed_eq (hcont.mul continuous_const) (continuous_const.mul hcont)
  have hW_stab : ∀ (b : F), ∀ z ∈ W_comm, ∀ y ∈ W_comm,
      algebraMap B Ev (algebraMap F B b) • (z - y) ∈ W_comm := by
    intro b z hz y hy
    change matOf (algebraMap B Ev (algebraMap F B b) • (z - y)) true * a' =
      a' * matOf (algebraMap B Ev (algebraMap F B b) • (z - y)) true
    have hlin : matOf (algebraMap B Ev (algebraMap F B b) • (z - y)) true =
        algebraMap B Ev (algebraMap F B b) • (matOf z true - matOf y true) := by
      simp only [matOf, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.smul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul, smul_smul]
      congr 1; ring
    rw [hlin, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hz, hy]
  have hW_sat : ∀ w : T₀ → Ev, (∀ f ∈ vanI Y₂, aeval w f = 0) →
      w ∈ closure (EnvB.incT B Ev '' (V_F : Set (T₀ → B))) → w ∈ W_comm := by
    intro w hw_van hw_cl
    let x_vec : V4WTDU.Z n → Ev := fun z => aeval w (Φ z)
    have hx_van : ∀ f ∈ vanI (pts G), aeval x_vec f = 0 := by
      intro f hf
      have hf' : aeval Φ f ∈ vanI Y₂ := by
        rw [EnvB.memV]
        intro u hu
        rw [aeval_comp]
        exact EnvB.memV.mp hf _ (hΦ_maps u hu)
      have h0 := hw_van (aeval Φ f) hf'
      change aeval (fun z => aeval w (Φ z)) f = 0
      rwa [← aeval_comp]
    obtain ⟨gE, hgE_eqs, hgE_coord⟩ := EnvB.isPoint hG' x_vec hx_van
    have hgE_mat : gE.val = matOf w true := by
      ext i j
      have h1 : gE.val i j = aeval w (Φ (true, i, j)) := congrFun hgE_coord (true, i, j)
      simp only [Φ, matOf, map_sum, aeval_C_mul_X,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply] at h1 ⊢
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      change coeV (V v) (αBinv * c k i j) * w (true, k) =
        coeV (V v) αBinv * w (true, k) * coeV (V v) (c k i j)
      rw [map_mul]; ring
    -- Show `gE.val ∈ lc d v` using `hc_local` and `w ∈ closure (incT '' V_F)`
    have hgE_loc : gE.val ∈ closure {m : Matrix (Fin n) (Fin n) Ev |
        ∃ b, ((∀ i j, IsSeparable F (b i j)) ∧
          ∀ g : Γ, (d g).val.val * (Matrix.of fun i j => g (b (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv = b) ∧
        ∀ i j, m i j = coeV (V v) (b i j)} := by
      rw [hgE_mat]
      have hbase : ∀ i : Fin m₀, coeV (V v) αBinv * w (true, i) ∈
          closure (Set.range fun y : F => coeV (V v) (algebraMap F B y)) := by
        intro i
        have hwi : w (true, i) ∈ closure (Set.range fun y : F => coeV (V v) (algebraMap F B y)) := by
          have hcont : Continuous (fun z : T₀ → Ev => z (true, i)) := continuous_apply (true, i)
          exact map_mem_closure (f := fun z : T₀ → Ev => z (true, i)) hcont hw_cl (by
            rintro _ ⟨u, hu, rfl⟩
            obtain ⟨y, hy⟩ := hu (true, i)
            exact ⟨y, by change coeV (V v) (algebraMap F B y) = coeV (V v) (u (true, i)); rw [hy]⟩)
        have hcont2 : Continuous (fun t : Ev => coeV (V v) αBinv * t) :=
          continuous_const.mul continuous_id
        refine map_mem_closure (f := fun t : Ev => coeV (V v) αBinv * t) hcont2 hwi ?_
        rintro _ ⟨y, rfl⟩
        exact ⟨α.inv * y, by
          change coeV (V v) (algebraMap F B (α.inv * y)) = coeV (V v) αBinv * coeV (V v) (algebraMap F B y)
          rw [map_mul, map_mul]⟩
      exact ((hc_local v).2.1 (fun i => coeV (V v) αBinv * w (true, i))).mpr hbase
    have hres := hcomm gE hgE_eqs hgE_loc
    rwa [hgE_mat] at hres
  have hspan := EnvB.spans V_F hVF_span x1 hx1_V hx1_Y₂ hx1_int hPF_ret hPF_pres
    π_f hπ_ne hπ_tend W_comm hW_closed hW_stab hW_sat
  -- Conclude: for every `g ∈ G`, `evalΨ (ICv.coord g) ∈ Y₂` is a `B`-linear combo of elements in `W_comm`
  intro g hgG
  have hu_mem := hspan (hΨ_maps (ICv.coord g) ⟨g, hgG, rfl⟩)
  have hΦ_g : matOf (EnvB.incT B Ev (evalΨ (ICv.coord g))) true = (coeV (V v)).mapMatrix g.val := by
    have htr : EnvB.mat (ICv.coord g) true ∈ Submodule.span B (Set.range c) := by
      rw [hc_span]; exact Submodule.subset_span ⟨⟨g, hgG⟩, rfl⟩
    have hfl : EnvB.mat (ICv.coord g) false ∈ Submodule.span B (Set.range c) := by
      rw [hc_span]; exact Submodule.subset_span ⟨⟨g⁻¹, G.inv_mem hgG⟩, rfl⟩
    have heq := hΦΨ_on_alg (ICv.coord g) htr hfl
    ext i j
    have hij : evalΦ (evalΨ (ICv.coord g)) (true, i, j) = g.val i j := congrFun heq (true, i, j)
    have hmap := congrArg (coeV (V v)) hij
    simp only [evalΦ, Φ, matOf, EnvB.incT, map_sum, aeval_C_mul_X, Algebra.algebraMap_self,
      RingHom.id_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.mapMatrix_apply, Matrix.map_apply] at hmap ⊢
    rw [← hmap]
    refine Finset.sum_congr rfl fun k _ => ?_
    change coeV (V v) αBinv * coeV (V v) (evalΨ (ICv.coord g) (true, k)) * coeV (V v) (c k i j) =
      coeV (V v) (αBinv * c k i j * evalΨ (ICv.coord g) (true, k))
    rw [map_mul, map_mul]; ring
  rw [← hΦ_g]
  have hspan_W : ∀ z ∈ Submodule.span B {z | z ∈ V_F ∧ EnvB.incT B Ev z ∈ W_comm},
      EnvB.incT B Ev z ∈ W_comm := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hz.2
    | zero =>
      change matOf (EnvB.incT B Ev 0) true * a' = a' * matOf (EnvB.incT B Ev 0) true
      have h0 : matOf (EnvB.incT B Ev 0) true = 0 := by
        simp [matOf, EnvB.incT]
      rw [h0, zero_mul, mul_zero]
    | add x y _ _ hx hy =>
      change matOf (EnvB.incT B Ev (x + y)) true * a' = a' * matOf (EnvB.incT B Ev (x + y)) true
      have hadd : matOf (EnvB.incT B Ev (x + y)) true =
          matOf (EnvB.incT B Ev x) true + matOf (EnvB.incT B Ev y) true := by
        simp only [matOf, EnvB.incT, Pi.add_apply, map_add, mul_add, add_smul, Finset.sum_add_distrib]
      rw [hadd, Matrix.add_mul, Matrix.mul_add, hx, hy]
    | smul r_s x _ hx =>
      change matOf (EnvB.incT B Ev (r_s • x)) true * a' = a' * matOf (EnvB.incT B Ev (r_s • x)) true
      have hsm : matOf (EnvB.incT B Ev (r_s • x)) true =
          coeV (V v) r_s • matOf (EnvB.incT B Ev x) true := by
        ext a b
        simp only [matOf, EnvB.incT, Pi.smul_apply, smul_eq_mul, map_mul, Matrix.sum_apply,
          Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change coeV (V v) αBinv * (coeV (V v) r_s * coeV (V v) (x (true, i))) * coeV (V v) (c i a b) =
          coeV (V v) r_s * (coeV (V v) αBinv * coeV (V v) (x (true, i)) * coeV (V v) (c i a b))
        ring
      rw [hsm, Matrix.smul_mul, Matrix.mul_smul, hx]
  exact hspan_W (evalΨ (ICv.coord g)) hu_mem

set_option maxHeartbeats 1800000 in
/-- Any `a' ∈ G(E)` commuting with `inc g.val` for all `g ∈ G` is diagonal `T w t`
with `(ev t d.1)^2 = 1` for all `d ∈ D`, and commutes with every `j ∈ G(E)`. -/
theorem center_diag_and_roots
    {n r : ℕ} {B E : Type} [Field B] [IsAlgClosed B] [Field E]
    (inc : B →+* E)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hG : ∀ g : (Matrix (Fin n) (Fin n) B)ˣ, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom B) (V4WTDU.cd g.val g.inv) f = 0)
    (hmd : V4WTDU.md B G w D)
    (a' : (Matrix (Fin n) (Fin n) E)ˣ)
    (ha'_eqs : ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd a'.val a'.inv) f = 0)
    (ha'_comm : ∀ g ∈ G, inc.mapMatrix g.val * a'.val = a'.val * inc.mapMatrix g.val) :
    (∃! t : Fin r → Eˣ, a'.val = V4WTDU.T w t) ∧
    (∀ t : Fin r → Eˣ, a'.val = V4WTDU.T w t → ∀ d ∈ D, (V4WTDU.ev t d.1) ^ 2 = 1) ∧
    (∀ j : (Matrix (Fin n) (Fin n) E)ˣ,
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd j.val j.inv) f = 0) →
      j.val * a'.val = a'.val * j.val) := by
  classical
  letI : Algebra B E := inc.toAlgebra
  have hw_span := hmd.2.2.2.1
  have htor := hmd.2.2.2.2.1
  have hmax := hmd.2.2.2.2.2.1
  have hroots := hmd.2.2.2.2.2.2
  -- Helper: given a finite set `F_extra ⊆ E`, specialize `a'` along a `B`-hom `φ : A →ₐ[B] B`
  have hspec : ∀ (F_extra : Set E), F_extra.Finite →
      let A := Algebra.adjoin B (F_extra ∪ Set.range (ICv.coord a'))
      ∀ (φ : A →+* B), (∀ c : B, φ (algebraMap B A c) = c) →
      ∀ (xA : (Matrix (Fin n) (Fin n) A)ˣ),
        ICv.mp A.val.toRingHom xA = a' →
        let gB := ICv.mp φ xA
        gB ∈ G ∧ (∀ g ∈ G, g.val * gB.val = gB.val * g.val) ∧
        (∃ tB : Fin r → Bˣ, gB.val = V4WTDU.T w tB) := by
    intro F_extra _ A φ hφ xA hxA gB
    have hga : ICv.good S xA := fun p hp => Subtype.ext (by
      change A.val.toRingHom (ICv.ev xA p) = 0
      rw [ICv.evmap, hxA]; exact ha'_eqs p hp)
    have hgB_mem : gB ∈ G := (hG gB).mpr (ICv.go φ hga)
    have hgB_comm : ∀ g ∈ G, g.val * gB.val = gB.val * g.val := by
      intro g hg
      have hcommA : (algebraMap B A).mapMatrix g.val * xA.val =
          xA.val * (algebraMap B A).mapMatrix g.val := by
        ext i j
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) (ha'_comm g hg)
        have hxA_val : A.val.toRingHom.mapMatrix xA.val = a'.val := congrArg Units.val hxA
        simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at h1
        change A.val (((algebraMap B A).mapMatrix g.val * xA.val) i j) =
          A.val ((xA.val * (algebraMap B A).mapMatrix g.val) i j)
        simp only [Matrix.mul_apply, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
          AlgHom.commutes]
        have hx_entry : ∀ a b : Fin n, A.val (xA.val a b) = a'.val a b := fun a b =>
          congrArg (fun M : Matrix (Fin n) (Fin n) E => M a b) hxA_val
        simp_rw [hx_entry]
        exact h1
      have hmap := congrArg φ.mapMatrix hcommA
      have hφg : φ.mapMatrix ((algebraMap B A).mapMatrix g.val) = g.val := by
        ext i j; exact hφ (g.val i j)
      have hmulL : φ.mapMatrix ((algebraMap B A).mapMatrix g.val * xA.val) =
          g.val * gB.val := by
        rw [map_mul, hφg]; rfl
      have hmulR : φ.mapMatrix (xA.val * (algebraMap B A).mapMatrix g.val) =
          gB.val * g.val := by
        rw [map_mul, hφg]; rfl
      rw [← hmulL, ← hmulR, hmap]
    have hgB_tor : ∃ tB : Fin r → Bˣ, gB.val = V4WTDU.T w tB := by
      apply hmax gB hgB_mem
      intro t
      obtain ⟨g, hgG, hgt⟩ := htor t
      rw [← hgt]
      exact (hgB_comm g hgG).symm
    exact ⟨hgB_mem, hgB_comm, hgB_tor⟩
  -- Helper: produce a `B`-algebra homomorphism `A →ₐ[B] B` for any finite-type nontrivial `B`-algebra `A`
  have hpointB : ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra B A] [Algebra.FiniteType B A],
      Nonempty (A →ₐ[B] B) := fun A _ _ _ _ => by
    obtain ⟨m, hm⟩ := Ideal.exists_maximal A
    letI : Field (A ⧸ m) := Ideal.Quotient.field m
    letI := finite_of_finite_type_of_isJacobsonRing B (A ⧸ m)
    let t : A ⧸ m →ₐ[B] B := IsAlgClosed.lift
    exact ⟨t.comp (Ideal.Quotient.mkₐ B m)⟩
  -- 1. Show `a'` is diagonal
  have hdiag : ∀ i j : Fin n, i ≠ j → a'.val i j = 0 := by
    intro i j hij
    by_contra hnz
    let F_ex : Set E := {(a'.val i j)⁻¹}
    let A := Algebra.adjoin B (F_ex ∪ Set.range (ICv.coord a'))
    have : Algebra.FiniteType B A :=
      Algebra.FiniteType.adjoin_of_finite ((Set.finite_singleton _).union (Set.finite_range _))
    obtain ⟨xA, hxA⟩ := ICv.lift A a' (fun z => Algebra.subset_adjoin (Or.inr (Set.mem_range_self z)))
    obtain ⟨φ⟩ := hpointB A
    obtain ⟨_, _, tB, htB⟩ := hspec F_ex (Set.finite_singleton _) φ.toRingHom
      (fun c => φ.commutes c) xA hxA
    have hzero : φ (xA.val i j) = 0 := by
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) htB
      simpa [ICv.mp, V4WTDU.T, Matrix.diagonal_apply, hij] using h1
    let u : A := ⟨(a'.val i j)⁻¹, Algebra.subset_adjoin (Or.inl rfl)⟩
    have hprod : xA.val i j * u = 1 := Subtype.ext (by
      have hv : (xA.val i j : E) = a'.val i j := congrArg (fun x : (Matrix (Fin n) (Fin n) E)ˣ => x.val i j) hxA
      change (xA.val i j : E) * (a'.val i j)⁻¹ = 1
      rw [hv, mul_inv_cancel₀ hnz])
    have hcontr := congrArg φ hprod
    rw [map_mul, hzero, zero_mul, map_one] at hcontr
    exact zero_ne_one hcontr
  -- 2. Construct `t : Fin r → Eˣ` via spanning basis `e_bas`
  have hdiag_ne : ∀ i : Fin n, a'.val i i ≠ 0 := by
    intro i h0
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i i) a'.val_inv
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hsum : ∑ k : Fin n, a'.val i k * a'.inv k i = 0 :=
      Finset.sum_eq_zero fun k _ => by
        by_cases hki : i = k
        · subst hki; rw [h0, zero_mul]
        · rw [hdiag i k hki, zero_mul]
    rw [hsum] at h1
    exact zero_ne_one h1
  have hbasis : ∀ k : Fin r, ∃ e : Fin n → ℤ, ∀ j, Pi.single (M := fun _ : Fin r => ℤ) k 1 j = ∑ i, e i * w i j :=
    fun k => hw_span (Pi.single (M := fun _ : Fin r => ℤ) k 1)
  choose e_bas he_bas using hbasis
  let diagU : Fin n → Eˣ := fun i => Units.mk0 (a'.val i i) (hdiag_ne i)
  let tE : Fin r → Eˣ := fun k => ∏ i : Fin n, (diagU i) ^ (e_bas k i)
  have htE_eq : a'.val = V4WTDU.T w tE := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [V4WTDU.T, Matrix.diagonal_apply_eq]
      by_contra hne
      let δ : E := a'.val i i - (V4WTDU.ev tE (w i)).val
      have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
      let F_ex : Set E := insert δ⁻¹ (Set.range fun k : Fin n => (a'.val k k)⁻¹)
      let A := Algebra.adjoin B (F_ex ∪ Set.range (ICv.coord a'))
      haveI : Algebra.FiniteType B A := Algebra.FiniteType.adjoin_of_finite
        (((Set.finite_range _).insert _).union (Set.finite_range _))
      obtain ⟨xA, hxA⟩ := ICv.lift A a' (fun z => Algebra.subset_adjoin (Or.inr (Set.mem_range_self z)))
      obtain ⟨φ⟩ := hpointB A
      obtain ⟨_, _, tB, htB⟩ := hspec F_ex ((Set.finite_range _).insert _) φ.toRingHom
        (fun c => φ.commutes c) xA hxA
      let diagA : Fin n → Aˣ := fun k =>
        ⟨xA.val k k, ⟨(a'.val k k)⁻¹, Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _ ⟨k, rfl⟩))⟩,
          Subtype.ext (by
            have hv : (xA.val k k : E) = a'.val k k :=
              congrArg (fun x : (Matrix (Fin n) (Fin n) E)ˣ => x.val k k) hxA
            change (xA.val k k : E) * (a'.val k k)⁻¹ = 1; rw [hv, mul_inv_cancel₀ (hdiag_ne k)]),
          Subtype.ext (by
            have hv : (xA.val k k : E) = a'.val k k :=
              congrArg (fun x : (Matrix (Fin n) (Fin n) E)ˣ => x.val k k) hxA
            change (a'.val k k)⁻¹ * (xA.val k k : E) = 1; rw [hv, inv_mul_cancel₀ (hdiag_ne k)])⟩
      let tA : Fin r → Aˣ := fun k => ∏ l : Fin n, (diagA l) ^ (e_bas k l)
      have htA_val : ∀ k : Fin r, (tA k).val.val = (tE k).val := by
        intro k
        have hhom : Units.map A.val.toRingHom.toMonoidHom (tA k) = tE k := by
          simp only [tA, tE, map_prod, map_zpow]
          refine Finset.prod_congr rfl fun l _ => congrArg (· ^ e_bas k l) (Units.ext ?_)
          exact congrArg (fun x : (Matrix (Fin n) (Fin n) E)ˣ => x.val l l) hxA
        exact congrArg Units.val hhom
      have hφ_diag : ∀ l : Fin n, Units.map φ.toRingHom.toMonoidHom (diagA l) = V4WTDU.ev tB (w l) := by
        intro l
        apply Units.ext
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M l l) htB
        simpa [ICv.mp, V4WTDU.T, Matrix.diagonal_apply_eq, diagA] using h1
      have hφ_tA : ∀ k : Fin r, Units.map φ.toRingHom.toMonoidHom (tA k) = tB k := by
        intro k
        simp only [tA, map_prod, map_zpow, hφ_diag]
        simp only [V4WTDU.ev]
        simp_rw [← Finset.prod_zpow]
        rw [Finset.prod_comm]
        have hinner : ∀ l : Fin r, ∏ m : Fin n, (tB l ^ w m l) ^ e_bas k m =
            tB l ^ (Pi.single (M := fun _ : Fin r => ℤ) k 1 l) := by
          intro l
          rw [he_bas k l]
          simp only [← zpow_mul, mul_comm (w _ l) (e_bas k _)]
          rw [prod_zpow_sum]
        simp_rw [hinner]
        rw [Finset.prod_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      let evA : Aˣ := ∏ k : Fin r, (tA k) ^ (w i k)
      have hevA_val : (evA.val : E) = (V4WTDU.ev tE (w i)).val := by
        have h1 : Units.map A.val.toRingHom.toMonoidHom evA = V4WTDU.ev tE (w i) := by
          simp only [evA, V4WTDU.ev, map_prod, map_zpow]
          exact Finset.prod_congr rfl fun k _ => congrArg (· ^ w i k) (Units.ext (htA_val k))
        exact congrArg Units.val h1
      let δA : A := xA.val i i - evA.val
      have hδA_val : (δA : E) = δ := by
        have hv : (xA.val i i : E) = a'.val i i :=
          congrArg (fun x : (Matrix (Fin n) (Fin n) E)ˣ => x.val i i) hxA
        change (xA.val i i : E) - (evA.val : E) = _
        rw [hv, hevA_val]
      have hφ_δA : φ δA = 0 := by
        simp only [δA, map_sub]
        have h1 : φ (xA.val i i) = (V4WTDU.ev tB (w i)).val := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i i) htB
          simpa [ICv.mp, V4WTDU.T, Matrix.diagonal_apply_eq] using this
        have h2 : φ evA.val = (V4WTDU.ev tB (w i)).val := by
          have h3 : Units.map φ.toRingHom.toMonoidHom evA = V4WTDU.ev tB (w i) := by
            simp only [evA, V4WTDU.ev, map_prod, map_zpow, hφ_tA]
          exact congrArg Units.val h3
        rw [h1, h2, sub_self]
      let u : A := ⟨δ⁻¹, Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _))⟩
      have hprod : δA * u = 1 := Subtype.ext (by
        change (δA : E) * δ⁻¹ = 1; rw [hδA_val, mul_inv_cancel₀ hδ])
      have hcontr := congrArg φ hprod
      rw [map_mul, hφ_δA, zero_mul, map_one] at hcontr
      exact zero_ne_one hcontr
    · rw [V4WTDU.T, Matrix.diagonal_apply_ne _ hij]
      exact hdiag i j hij
  have ht_uniq : ∀ t : Fin r → Eˣ, a'.val = V4WTDU.T w t → t = tE := by
    intro t ht
    ext k
    have hdiag_t : ∀ i : Fin n, diagU i = V4WTDU.ev t (w i) := by
      intro i
      apply Units.ext
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i i) ht
      simpa [diagU, V4WTDU.T, Matrix.diagonal_apply_eq] using h1
    have ht_rec : t k = ∏ i : Fin n, (V4WTDU.ev t (w i)) ^ (e_bas k i) := by
      simp only [V4WTDU.ev]
      simp_rw [← Finset.prod_zpow]
      rw [Finset.prod_comm]
      have hinner : ∀ l : Fin r, ∏ i : Fin n, (t l ^ w i l) ^ e_bas k i =
          t l ^ (Pi.single (M := fun _ : Fin r => ℤ) k 1 l) := by
        intro l
        rw [he_bas k l]
        simp only [← zpow_mul, mul_comm (w _ l) (e_bas k _)]
        rw [prod_zpow_sum]
      simp_rw [hinner]
      rw [Finset.prod_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [ht_rec]
    simp_rw [← hdiag_t]
    rfl
  -- 3. `(ev t d.1)^2 = 1` for all `d ∈ D`
  have hroots_sq : ∀ t : Fin r → Eˣ, a'.val = V4WTDU.T w t → ∀ d ∈ D, (V4WTDU.ev t d.1) ^ 2 = 1 := by
    intro t ht d hd
    obtain ⟨_, hpair2, gw, hgwG, hgw_conj⟩ := (hroots d.1 d.2).mp hd
    have hcomm_gw := ha'_comm gw hgwG
    rw [ht] at hcomm_gw
    -- Transport `hgw_conj` to `E` using `inc`? Even simpler: `gw.val * T w t = T w t * gw.val`
    -- implies over `B` via `ICv.point` that `(ev t d.1)^2 = 1`!
    by_contra hne
    let δ : E := ((V4WTDU.ev t d.1) ^ 2).val - 1
    have hδ : δ ≠ 0 := sub_ne_zero.mpr fun h => hne (Units.ext h)
    let F_ex : Set E := insert δ⁻¹ (Set.range fun k : Fin n => (a'.val k k)⁻¹)
    let A := Algebra.adjoin B (F_ex ∪ Set.range (ICv.coord a'))
    have : Algebra.FiniteType B A := Algebra.FiniteType.adjoin_of_finite
      (((Set.finite_range _).insert _).union (Set.finite_range _))
    obtain ⟨xA, hxA⟩ := ICv.lift A a' (fun z => Algebra.subset_adjoin (Or.inr (Set.mem_range_self z)))
    obtain ⟨φ⟩ := hpointB A
    obtain ⟨_, hgB_comm, tB, htB⟩ := hspec F_ex ((Set.finite_range _).insert _) φ.toRingHom
      (fun c => φ.commutes c) xA hxA
    have hB_sq : (V4WTDU.ev tB d.1) ^ 2 = 1 := by
      have hc := hgw_conj tB
      have hcommB := hgB_comm gw hgwG
      have heqT : V4WTDU.T w (fun k => tB k / V4WTDU.ev tB d.1 ^ d.2 k) = V4WTDU.T w tB := by
        rw [← hc, ← htB, hcommB, mul_assoc, gw.val_inv, mul_one]
      have hdiv : ∀ k : Fin r, tB k / V4WTDU.ev tB d.1 ^ d.2 k = tB k := by
        have hdiag_eq : ∀ i : Fin n,
            V4WTDU.ev (fun k => tB k / V4WTDU.ev tB d.1 ^ d.2 k) (w i) = V4WTDU.ev tB (w i) := by
          intro i
          apply Units.ext
          have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i i) heqT
          simpa [V4WTDU.T, Matrix.diagonal_apply_eq] using h1
        intro k
        have hrec : ∀ s : Fin r → Bˣ, s k = ∏ i : Fin n, (V4WTDU.ev s (w i)) ^ (e_bas k i) := by
          intro s
          simp only [V4WTDU.ev]
          simp_rw [← Finset.prod_zpow]
          rw [Finset.prod_comm]
          have hinner : ∀ l : Fin r, ∏ i : Fin n, (s l ^ w i l) ^ e_bas k i =
              s l ^ (Pi.single (M := fun _ : Fin r => ℤ) k 1 l) := by
            intro l
            rw [he_bas k l]
            simp only [← zpow_mul, mul_comm (w _ l) (e_bas k _)]
            rw [prod_zpow_sum]
          simp_rw [hinner]
          rw [Finset.prod_eq_single k]
          · simp
          · intro l _ hlk; simp [hlk]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        rw [hrec (fun k => tB k / V4WTDU.ev tB d.1 ^ d.2 k), hrec tB]
        exact Finset.prod_congr rfl fun i _ => by rw [hdiag_eq i]
      have hpow_d2 : ∀ k : Fin r, (V4WTDU.ev tB d.1) ^ d.2 k = 1 := fun k => by
        have h1 := hdiv k
        rw [div_eq_iff_eq_mul, left_eq_mul] at h1
        exact h1
      have hpow2 : (V4WTDU.ev tB d.1) ^ V4WTDU.pair d.1 d.2 = 1 := by
        rw [V4WTDU.pair, ← prod_zpow_sum]
        refine Finset.prod_eq_one fun k _ => ?_
        rw [mul_comm, zpow_mul, hpow_d2 k, one_zpow]
      rw [hpair2] at hpow2
      exact_mod_cast hpow2
    -- Map `tE = t` via `tA` and compare with `tB`
    have ht_eq_tE : t = tE := ht_uniq t ht
    subst ht_eq_tE
    let diagA : Fin n → Aˣ := fun k =>
      ⟨xA.val k k, ⟨(a'.val k k)⁻¹, Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _ ⟨k, rfl⟩))⟩,
        Subtype.ext (by
          have hv : (xA.val k k : E) = a'.val k k :=
            congrArg (fun x : (Matrix (Fin n) (Fin n) E)ˣ => x.val k k) hxA
          change (xA.val k k : E) * (a'.val k k)⁻¹ = 1; rw [hv, mul_inv_cancel₀ (hdiag_ne k)]),
        Subtype.ext (by
          have hv : (xA.val k k : E) = a'.val k k :=
            congrArg (fun x : (Matrix (Fin n) (Fin n) E)ˣ => x.val k k) hxA
          change (a'.val k k)⁻¹ * (xA.val k k : E) = 1; rw [hv, inv_mul_cancel₀ (hdiag_ne k)])⟩
    let tA : Fin r → Aˣ := fun k => ∏ l : Fin n, (diagA l) ^ (e_bas k l)
    have htA_val : ∀ k : Fin r, (tA k).val.val = (tE k).val := by
      intro k
      have hhom : Units.map A.val.toRingHom.toMonoidHom (tA k) = tE k := by
        simp only [tA, tE, map_prod, map_zpow]
        refine Finset.prod_congr rfl fun l _ => congrArg (· ^ e_bas k l) (Units.ext ?_)
        exact congrArg (fun x : (Matrix (Fin n) (Fin n) E)ˣ => x.val l l) hxA
      exact congrArg Units.val hhom
    have hφ_diag : ∀ l : Fin n, Units.map φ.toRingHom.toMonoidHom (diagA l) = V4WTDU.ev tB (w l) := by
      intro l
      apply Units.ext
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M l l) htB
      simpa [ICv.mp, V4WTDU.T, Matrix.diagonal_apply_eq, diagA] using h1
    have hφ_tA : ∀ k : Fin r, Units.map φ.toRingHom.toMonoidHom (tA k) = tB k := by
      intro k
      simp only [tA, map_prod, map_zpow, hφ_diag]
      simp only [V4WTDU.ev]
      simp_rw [← Finset.prod_zpow]
      rw [Finset.prod_comm]
      have hinner : ∀ l : Fin r, ∏ m : Fin n, (tB l ^ w m l) ^ e_bas k m =
          tB l ^ (Pi.single (M := fun _ : Fin r => ℤ) k 1 l) := by
        intro l
        rw [he_bas k l]
        simp only [← zpow_mul, mul_comm (w _ l) (e_bas k _)]
        rw [prod_zpow_sum]
      simp_rw [hinner]
      rw [Finset.prod_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    let evAd : Aˣ := ∏ k : Fin r, (tA k) ^ (d.1 k)
    let δA : A := (evAd ^ 2).val - 1
    have hδA_val : (δA : E) = δ := by
      have h1 : Units.map A.val.toRingHom.toMonoidHom (evAd ^ 2) = (V4WTDU.ev tE d.1) ^ 2 := by
        simp only [map_pow, evAd, V4WTDU.ev, map_prod, map_zpow]
        congr 1
        exact Finset.prod_congr rfl fun k _ => congrArg (· ^ d.1 k) (Units.ext (htA_val k))
      have h1' : ((evAd ^ 2).val : E) = ((V4WTDU.ev tE d.1) ^ 2).val := congrArg Units.val h1
      change ((evAd ^ 2).val : E) - 1 = _
      rw [h1']
    have hφ_δA : φ δA = 0 := by
      have h1 : Units.map φ.toRingHom.toMonoidHom (evAd ^ 2) = (V4WTDU.ev tB d.1) ^ 2 := by
        simp only [map_pow, evAd, V4WTDU.ev, map_prod, map_zpow, hφ_tA]
      have h1' : φ (evAd ^ 2).val = ((V4WTDU.ev tB d.1) ^ 2).val := congrArg Units.val h1
      simp only [δA, map_sub, map_one, h1', hB_sq, Units.val_one, sub_self]
    let u : A := ⟨δ⁻¹, Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _))⟩
    have hprod : δA * u = 1 := Subtype.ext (by
      change (δA : E) * δ⁻¹ = 1; rw [hδA_val, mul_inv_cancel₀ hδ])
    have hcontr := congrArg φ hprod
    rw [map_mul, hφ_δA, zero_mul, map_one] at hcontr
    exact zero_ne_one hcontr
  -- 4. Commutes with every `j ∈ G(E)` via `ICv.point`
  have hcomm_j : ∀ j : (Matrix (Fin n) (Fin n) E)ˣ,
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd j.val j.inv) f = 0) →
      j.val * a'.val = a'.val * j.val := by
    intro j hj_eqs
    ext i k
    by_contra hne
    let δ : E := (j.val * a'.val) i k - (a'.val * j.val) i k
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
    let F_ex : Set E := insert δ⁻¹ (Set.range (ICv.coord j))
    let A := Algebra.adjoin B (F_ex ∪ Set.range (ICv.coord a'))
    have : Algebra.FiniteType B A := Algebra.FiniteType.adjoin_of_finite
      (((Set.finite_range _).insert _).union (Set.finite_range _))
    obtain ⟨xA, hxA⟩ := ICv.lift A a' (fun z => Algebra.subset_adjoin (Or.inr (Set.mem_range_self z)))
    obtain ⟨jA, hjA⟩ := ICv.lift A j (fun z => Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _ (Set.mem_range_self z))))
    obtain ⟨φ⟩ := hpointB A
    obtain ⟨_, hgB_comm, _⟩ := hspec F_ex ((Set.finite_range _).insert _) φ.toRingHom
      (fun c => φ.commutes c) xA hxA
    have hjB_mem : ICv.mp φ.toRingHom jA ∈ G := (hG _).mpr (ICv.go φ.toRingHom (fun p hp =>
      Subtype.ext (by
        change A.val.toRingHom (ICv.ev jA p) = 0
        rw [ICv.evmap, hjA]; exact hj_eqs p hp)))
    have hcommB := hgB_comm _ hjB_mem
    let δA : A := (jA.val * xA.val) i k - (xA.val * jA.val) i k
    have hδA_val : (δA : E) = δ := by
      have h1 : A.val.toRingHom.mapMatrix xA.val = a'.val := congrArg Units.val hxA
      have h2 : A.val.toRingHom.mapMatrix jA.val = j.val := congrArg Units.val hjA
      change ((jA.val * xA.val) i k : E) - ((xA.val * jA.val) i k : E) = _
      have hmul1 : ((jA.val * xA.val) i k : E) = (j.val * a'.val) i k := by
        rw [← h1, ← h2]; simp [Matrix.mul_apply]
      have hmul2 : ((xA.val * jA.val) i k : E) = (a'.val * j.val) i k := by
        rw [← h1, ← h2]; simp [Matrix.mul_apply]
      rw [hmul1, hmul2]
    have hφ_δA : φ δA = 0 := by
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i k) hcommB
      change φ ((jA.val * xA.val) i k - (xA.val * jA.val) i k) = 0
      rw [map_sub, sub_eq_zero]
      simpa [ICv.mp, Matrix.mul_apply] using h1
    let u : A := ⟨δ⁻¹, Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _))⟩
    have hprod : δA * u = 1 := Subtype.ext (by
      change (δA : E) * δ⁻¹ = 1; rw [hδA_val, mul_inv_cancel₀ hδ])
    have hcontr := congrArg φ hprod
    rw [map_mul, hφ_δA, zero_mul, map_one] at hcontr
    exact zero_ne_one hcontr
  exact ⟨⟨tE, htE_eq, ht_uniq⟩, hroots_sq, hcomm_j⟩

set_option maxHeartbeats 2800000 in
/-- If `a' ∈ G(E v) ∩ lc d v` commutes with `inc v g.val` for all `g ∈ G`,
then `a'` also lies in the untwisted local locus `lc (fun _ => 1) v`. -/
theorem center_mem_untwisted_loc
    (p n : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hG : ∀ g, g ∈ G ↔ ∀ f ∈ S,
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (V4WTDU.cd g.val g.inv) f = 0)
    (hprime : ∀ f h : MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F),
      (∀ g ∈ G, MvPolynomial.eval (V4WTDU.cd g.val g.inv) (f * h) = 0) →
      (∀ g ∈ G, MvPolynomial.eval (V4WTDU.cd g.val g.inv) f = 0) ∨
      (∀ g ∈ G, MvPolynomial.eval (V4WTDU.cd g.val g.inv) h = 0))
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hs : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hl : IsLocallyConstant d)
    (hsep : ∀ g x, x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F (((d g).val.val * (Matrix.of fun a b =>
        g (x.val (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv) i j))
    (hact : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val * (Matrix.of fun a' b' =>
        h (x.val (σ h⁻¹ a') (σ h⁻¹ b'))) * (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (hV : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (a' : (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (ha'_eqs : ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
      (V4WTDU.cd a'.val a'.inv) f = 0)
    (ha'_loc : a'.val ∈ closure {m : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
      ∃ b, ((∀ i j, IsSeparable F (b i j)) ∧
        ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
          (d g).val.val * (Matrix.of fun i j => g (b (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv = b) ∧
      ∀ i j, m i j = (↑(WithVal.toVal (V v).valuation (b i j)) : (V v).valuation.Completion)})
    (ha'_comm : ∀ g ∈ G, ((coeV (V v)).mapMatrix g.val) * a'.val = a'.val * ((coeV (V v)).mapMatrix g.val)) :
    a'.val ∈ closure {m : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
      ∃ b, ((∀ i j, IsSeparable F (b i j)) ∧
        ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
          (Matrix.of fun i j => g (b (σ g⁻¹ i) (σ g⁻¹ j))) = b) ∧
      ∀ i j, m i j = (↑(WithVal.toVal (V v).valuation (b i j)) : (V v).valuation.Completion)} := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let Ev := (V v).valuation.Completion
  have hEnv := Conjectures.LanglandsBridges.V4InnerSeparableEnvelopeBases p n F S G d V σ
    hn hG hprime ho hs hl hsep hact hV
  obtain ⟨_, _, m₀, _, b_bas, c_bas, _, _, _, _, hside_b, hside_c, _, _, _, _⟩ := hEnv
  obtain ⟨hb_ind, hb_span, hb_fix, hb_rat_iff, hb_local, _⟩ := hside_b
  obtain ⟨hc_ind, hc_span, hc_fix, hc_rat_iff, hc_local, _⟩ := hside_c
  -- Write `a'.val = ∑ i, u_i • inc (c_i)` with `u_i ∈ base v`
  obtain ⟨u, hu_eq, _⟩ := (hc_local v).2.2 a' ha'_eqs
  have hu_base : ∀ i : Fin m₀, u i ∈ closure (Set.range fun y : F => coeV (V v) (algebraMap F B y)) :=
    ((hc_local v).2.1 u).mp (hu_eq ▸ ha'_loc)
  -- Define the `F`-vector space `V_d = {x ∈ alg G | desc d x}` (isomorphic to `Fin m₀ → F` via `c_bas`)
  -- and its central subspace `Z_F = {v ∈ Fin m₀ → F | ∀ g ∈ G, g * (∑ v_i c_i) = (∑ v_i c_i) * g}`
  let Z_F : Submodule F (Fin m₀ → F) :=
    ⟨⟨⟨{r : Fin m₀ → F | ∀ g ∈ G,
        g.val * (∑ i : Fin m₀, algebraMap F B (r i) • c_bas i) =
        (∑ i : Fin m₀, algebraMap F B (r i) • c_bas i) * g.val},
      fun {r₁ r₂} h₁ h₂ g hg => by
        have hsum : (∑ i : Fin m₀, algebraMap F B ((r₁ + r₂) i) • c_bas i) =
            (∑ i : Fin m₀, algebraMap F B (r₁ i) • c_bas i) +
            (∑ i : Fin m₀, algebraMap F B (r₂ i) • c_bas i) := by
          simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
        rw [hsum, Matrix.mul_add, Matrix.add_mul, h₁ g hg, h₂ g hg]⟩,
      fun g _ => by simp⟩,
      fun s {r} hr g hg => by
        have hsm : (∑ i : Fin m₀, algebraMap F B ((s • r) i) • c_bas i) =
            algebraMap F B s • (∑ i : Fin m₀, algebraMap F B (r i) • c_bas i) := by
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum, smul_smul]
        rw [hsm, Matrix.mul_smul, Matrix.smul_mul, hr g hg]⟩
  -- Extend an `F`-basis of `Z_F` to a basis of `Fin m₀ → F` via a complement `C_F`
  obtain ⟨C_F, hCF⟩ := Submodule.exists_isCompl Z_F
  let pZ : (Fin m₀ → F) →ₗ[F] (Fin m₀ → F) := Z_F.subtype.comp (Z_F.projectionOnto C_F hCF)
  let pC : (Fin m₀ → F) →ₗ[F] (Fin m₀ → F) := C_F.subtype.comp (C_F.projectionOnto Z_F hCF.symm)
  have hp_add : ∀ r : Fin m₀ → F, pZ r + pC r = r := by
    intro r
    have htop : r ∈ Z_F ⊔ C_F := by rw [hCF.sup_eq_top]; trivial
    obtain ⟨z, hz, c_el, hc_el, rfl⟩ := Submodule.mem_sup.mp htop
    have hz1 : pZ z = z := congrArg Subtype.val (Submodule.projectionOnto_apply_left hCF ⟨z, hz⟩)
    have hz2 : pZ c_el = 0 := congrArg Subtype.val (Submodule.projectionOnto_apply_right hCF ⟨c_el, hc_el⟩)
    have hc1 : pC z = 0 := congrArg Subtype.val (Submodule.projectionOnto_apply_right hCF.symm ⟨z, hz⟩)
    have hc2 : pC c_el = c_el := congrArg Subtype.val (Submodule.projectionOnto_apply_left hCF.symm ⟨c_el, hc_el⟩)
    rw [map_add, map_add, hz1, hz2, hc1, hc2, add_zero, zero_add]
  -- Extend `pZ` and `pC` to `Ev` by their `F`-matrix entries
  let M_Z : Matrix (Fin m₀) (Fin m₀) F := Matrix.of fun i j => pZ (Pi.single j 1) i
  let M_C : Matrix (Fin m₀) (Fin m₀) F := Matrix.of fun i j => pC (Pi.single j 1) i
  have hM_add : M_Z + M_C = 1 := by
    ext i j
    have h1 := congrFun (hp_add (Pi.single j (1 : F))) i
    simpa [M_Z, M_C, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  let embF : F →+* Ev := (coeV (V v)).comp (algebraMap F B)
  let uZ : Fin m₀ → Ev := (embF.mapMatrix M_Z).mulVec u
  let uC : Fin m₀ → Ev := (embF.mapMatrix M_C).mulVec u
  have hu_split : u = uZ + uC := by
    have h1 : (embF.mapMatrix M_Z + embF.mapMatrix M_C).mulVec u = u := by
      rw [← map_add, hM_add, map_one, Matrix.one_mulVec]
    simpa [uZ, uC, Matrix.add_mulVec] using h1.symm
  -- Every `j`-th column of `M_Z` is in `Z_F`, so `z_j := ∑ i, M_Z i j • c_bas i` commutes with all `G`
  let zCol : Fin m₀ → Matrix (Fin n) (Fin n) B :=
    fun j => ∑ i : Fin m₀, algebraMap F B (M_Z i j) • c_bas i
  have hzCol_comm : ∀ j : Fin m₀, ∀ g ∈ G, g.val * zCol j = zCol j * g.val := fun j =>
    (Z_F.projectionOnto C_F hCF (Pi.single j (1 : F))).property
  have hzCol_desc1 : ∀ j : Fin m₀,
      (∀ a b, IsSeparable F (zCol j a b)) ∧
      ∀ g : Γ, (Matrix.of fun a b => g (zCol j (σ g⁻¹ a) (σ g⁻¹ b))) = zCol j := by
    intro j
    have hdesc_d : (∀ a b, IsSeparable F (zCol j a b)) ∧
        ∀ g : Γ, (d g).val.val * (Matrix.of fun a b => g (zCol j (σ g⁻¹ a) (σ g⁻¹ b))) *
          (d g).val.inv = zCol j :=
      (hc_rat_iff (zCol j) (by
        rw [← hc_span]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))).mpr
        ⟨fun i => M_Z i j, rfl⟩
    refine ⟨hdesc_d.1, fun g => ?_⟩
    -- Since `zCol j` commutes with all of `G`, `(d g)⁻¹ * zCol j * (d g) = zCol j`
    have h1 := hdesc_d.2 g
    have hdg_comm := hzCol_comm j (d g).val (d g).property
    have h2 : (d g).val.inv * zCol j * (d g).val.val = zCol j := by
      rw [mul_assoc, ← hdg_comm, ← mul_assoc, (d g).val.inv_val, one_mul]
    calc
      (Matrix.of fun a b => g (zCol j (σ g⁻¹ a) (σ g⁻¹ b)))
          = (d g).val.inv * ((d g).val.val * (Matrix.of fun a b => g (zCol j (σ g⁻¹ a) (σ g⁻¹ b))) *
              (d g).val.inv) * (d g).val.val := by
            simp only [← mul_assoc, (d g).val.inv_val, one_mul]
            simp only [mul_assoc, (d g).val.inv_val, mul_one]
      _ = (d g).val.inv * zCol j * (d g).val.val := by rw [h1]
      _ = zCol j := h2
  -- Show `uC = 0`! Because `∑ i, uC i • inc (c_i)` commutes with all `inc g` (`g ∈ G`),
  -- and `C_F` intersects `Z_F` trivially!
  have huC_zero : uC = 0 := by
    have hcomm_C : ∀ g ∈ G,
        (coeV (V v)).mapMatrix g.val * (∑ i : Fin m₀, uC i • (coeV (V v)).mapMatrix (c_bas i)) =
        (∑ i : Fin m₀, uC i • (coeV (V v)).mapMatrix (c_bas i)) * (coeV (V v)).mapMatrix g.val := by
      intro g hg
      have hcomm_Z : (coeV (V v)).mapMatrix g.val * (∑ i : Fin m₀, uZ i • (coeV (V v)).mapMatrix (c_bas i)) =
          (∑ i : Fin m₀, uZ i • (coeV (V v)).mapMatrix (c_bas i)) * (coeV (V v)).mapMatrix g.val := by
        have hrew : (∑ i : Fin m₀, uZ i • (coeV (V v)).mapMatrix (c_bas i)) =
            ∑ j : Fin m₀, u j • (coeV (V v)).mapMatrix (zCol j) := by
          ext a b
          simp only [uZ, zCol, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, embF, RingHom.comp_apply,
            Finset.sum_mul]
          have hR : ∀ j : Fin m₀,
              u j * coeV (V v) (∑ i : Fin m₀, algebraMap F B (M_Z i j) * c_bas i a b) =
              ∑ i : Fin m₀, u j * (coeV (V v) (algebraMap F B (M_Z i j)) * coeV (V v) (c_bas i a b)) := fun j => by
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [map_mul]
          simp_rw [hR]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [hrew, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        rw [← map_mul, ← map_mul, hzCol_comm j g hg]
      have hsum_eq : a'.val = (∑ i : Fin m₀, uZ i • (coeV (V v)).mapMatrix (c_bas i)) +
          (∑ i : Fin m₀, uC i • (coeV (V v)).mapMatrix (c_bas i)) := by
        have h1 : a'.val = ∑ i : Fin m₀, u i • (coeV (V v)).mapMatrix (c_bas i) := hu_eq
        rw [h1, hu_split]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      have htot := ha'_comm g hg
      rw [hsum_eq, Matrix.mul_add, Matrix.add_mul, hcomm_Z] at htot
      exact add_left_cancel htot
    -- `c_bas i` spans `alg G = span_B(G)`, so commuting with all `g ∈ G` is equivalent to
    -- commuting with all `c_bas t` (`t : Fin m₀`). Moreover `c_bas t * c_bas i - c_bas i * c_bas t`
    -- lies in `alg G` and is `d`-fixed, hence expands in `c_bas` with `F`-coefficients!
    have hcomm_iff_c : ∀ (M : Matrix (Fin n) (Fin n) Ev),
        (∀ g ∈ G, (coeV (V v)).mapMatrix g.val * M = M * (coeV (V v)).mapMatrix g.val) ↔
        (∀ t : Fin m₀, (coeV (V v)).mapMatrix (c_bas t) * M = M * (coeV (V v)).mapMatrix (c_bas t)) := by
      intro M
      constructor
      · intro hM t
        have hct : c_bas t ∈ Submodule.span B (Set.range fun g : G => g.val.val) := by
          rw [← hc_span]; exact Submodule.subset_span ⟨t, rfl⟩
        refine Submodule.span_induction (p := fun X _ => (coeV (V v)).mapMatrix X * M = M * (coeV (V v)).mapMatrix X)
          ?_ ?_ ?_ ?_ hct
        · rintro _ ⟨g, rfl⟩; exact hM g.val g.property
        · simp
        · intro X Y _ _ hX hY; rw [map_add, Matrix.add_mul, Matrix.mul_add, hX, hY]
        · intro s X _ hX
          have hsm : (coeV (V v)).mapMatrix (s • X) = coeV (V v) s • (coeV (V v)).mapMatrix X := by
            ext a b; simp [Matrix.smul_apply]
          rw [hsm, Matrix.smul_mul, Matrix.mul_smul, hX]
      · intro hM g hg
        have hg_mem : g.val ∈ Submodule.span B (Set.range c_bas) := by
          rw [hc_span]; exact Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
        refine Submodule.span_induction (p := fun X _ => (coeV (V v)).mapMatrix X * M = M * (coeV (V v)).mapMatrix X)
          ?_ ?_ ?_ ?_ hg_mem
        · rintro _ ⟨t, rfl⟩; exact hM t
        · simp
        · intro X Y _ _ hX hY; rw [map_add, Matrix.add_mul, Matrix.mul_add, hX, hY]
        · intro s X _ hX
          have hsm : (coeV (V v)).mapMatrix (s • X) = coeV (V v) s • (coeV (V v)).mapMatrix X := by
            ext a b; simp [Matrix.smul_apply]
          rw [hsm, Matrix.smul_mul, Matrix.mul_smul, hX]
    -- Structure constants `commC t i k : F` of `c_bas t * c_bas i - c_bas i * c_bas t = ∑ k, commC t i k • c_bas k`
    have hcomm_alg : ∀ t i : Fin m₀,
        ∃ γ : Fin m₀ → F,
          c_bas t * c_bas i - c_bas i * c_bas t = ∑ k : Fin m₀, algebraMap F B (γ k) • c_bas k := by
      intro t i
      have hmul_alg : ∀ x y : Matrix (Fin n) (Fin n) B,
          x ∈ Submodule.span B (Set.range fun g : G => g.val.val) →
          y ∈ Submodule.span B (Set.range fun g : G => g.val.val) →
          x * y ∈ Submodule.span B (Set.range fun g : G => g.val.val) := by
        intro x y hx hy
        refine Submodule.span_induction (p := fun X _ => X * y ∈ Submodule.span B (Set.range fun g : G => g.val.val))
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨g₁, rfl⟩
          refine Submodule.span_induction (p := fun Y _ => g₁.val.val * Y ∈ Submodule.span B (Set.range fun g : G => g.val.val))
            ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨g₂, rfl⟩
            exact Submodule.subset_span ⟨g₁ * g₂, rfl⟩
          · simp
          · intro Y₁ Y₂ _ _ h₁ h₂; rw [Matrix.mul_add]; exact add_mem h₁ h₂
          · intro s Y _ hY; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hY
        · simp
        · intro X₁ X₂ _ _ h₁ h₂; rw [Matrix.add_mul]; exact add_mem h₁ h₂
        · intro s X _ hX; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hX
      have ht_mem : c_bas t ∈ Submodule.span B (Set.range fun g : G => g.val.val) := by
        rw [← hc_span]; exact Submodule.subset_span ⟨t, rfl⟩
      have hi_mem : c_bas i ∈ Submodule.span B (Set.range fun g : G => g.val.val) := by
        rw [← hc_span]; exact Submodule.subset_span ⟨i, rfl⟩
      have hsub_mem : c_bas t * c_bas i - c_bas i * c_bas t ∈ Submodule.span B (Set.range fun g : G => g.val.val) :=
        sub_mem (hmul_alg _ _ ht_mem hi_mem) (hmul_alg _ _ hi_mem ht_mem)
      have hdesc_mul : ∀ x y : Matrix (Fin n) (Fin n) B,
          ((∀ a b, IsSeparable F (x a b)) ∧ ∀ g : Γ, (d g).val.val * (Matrix.of fun a b => g (x (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv = x) →
          ((∀ a b, IsSeparable F (y a b)) ∧ ∀ g : Γ, (d g).val.val * (Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv = y) →
          ((∀ a b, IsSeparable F ((x * y) a b)) ∧ ∀ g : Γ, (d g).val.val * (Matrix.of fun a b => g ((x * y) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv = x * y) := by
        intro x y hx hy
        refine ⟨fun a b => ?_, fun g => ?_⟩
        · rw [← mem_separableClosure_iff, Matrix.mul_apply]
          exact sum_mem fun k _ => mul_mem (mem_separableClosure_iff.mpr (hx.1 a k)) (mem_separableClosure_iff.mpr (hy.1 k b))
        · have hmat : (Matrix.of fun a b => g ((x * y) (σ g⁻¹ a) (σ g⁻¹ b))) =
              (Matrix.of fun a b => g (x (σ g⁻¹ a) (σ g⁻¹ b))) * (Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b))) := by
            ext a b
            simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]
            exact (Fintype.sum_equiv (σ g⁻¹) _ _ fun _ => rfl).symm
          rw [hmat]
          calc
            (d g).val.val * ((Matrix.of fun a b => g (x (σ g⁻¹ a) (σ g⁻¹ b))) *
                (Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b)))) * (d g).val.inv
                = ((d g).val.val * (Matrix.of fun a b => g (x (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv) *
                  ((d g).val.val * (Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv) := by
                  simp only [mul_assoc, (d g).val.inv_val, one_mul, mul_one]
                  simp only [← mul_assoc]
                  congr 2
                  simp only [mul_assoc, (d g).val.inv_val, mul_one]
            _ = x * y := by rw [hx.2 g, hy.2 g]
      have h1 := hdesc_mul (c_bas t) (c_bas i) (hc_fix t).1 (hc_fix i).1
      have h2 := hdesc_mul (c_bas i) (c_bas t) (hc_fix i).1 (hc_fix t).1
      have hsub_desc : (∀ a b, IsSeparable F ((c_bas t * c_bas i - c_bas i * c_bas t) a b)) ∧
          ∀ g : Γ, (d g).val.val * (Matrix.of fun a b => g ((c_bas t * c_bas i - c_bas i * c_bas t) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv =
            c_bas t * c_bas i - c_bas i * c_bas t := by
        refine ⟨fun a b => ?_, fun g => ?_⟩
        · rw [← mem_separableClosure_iff, Matrix.sub_apply]
          exact sub_mem (mem_separableClosure_iff.mpr (h1.1 a b)) (mem_separableClosure_iff.mpr (h2.1 a b))
        · have hmat : (Matrix.of fun a b => g ((c_bas t * c_bas i - c_bas i * c_bas t) (σ g⁻¹ a) (σ g⁻¹ b))) =
              (Matrix.of fun a b => g ((c_bas t * c_bas i) (σ g⁻¹ a) (σ g⁻¹ b))) -
              (Matrix.of fun a b => g ((c_bas i * c_bas t) (σ g⁻¹ a) (σ g⁻¹ b))) := by
            ext a b; simp [Matrix.of_apply, Matrix.sub_apply, map_sub]
          rw [hmat, Matrix.mul_sub, Matrix.sub_mul, h1.2 g, h2.2 g]
      exact (hc_rat_iff _ hsub_mem).mp hsub_desc
    choose commC hcommC using hcomm_alg
    -- Define the `F`-linear map `T_F : C_F →ₗ[F] (Fin m₀ × Fin m₀ → F)` and show it is injective!
    let T_F : (Fin m₀ → F) →ₗ[F] (Fin m₀ × Fin m₀ → F) :=
      { toFun := fun r p => ∑ i : Fin m₀, r i * commC p.1 i p.2
        map_add' := fun r₁ r₂ => by ext p; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s r => by ext p; simp [Finset.mul_sum, mul_assoc] }
    have hTF_inj : Function.Injective (T_F.comp C_F.subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro r hr
      have hr_Z : r.val ∈ Z_F := by
        intro g hg
        have hc_comm : ∀ t : Fin m₀,
            c_bas t * (∑ i : Fin m₀, algebraMap F B (r.val i) • c_bas i) =
            (∑ i : Fin m₀, algebraMap F B (r.val i) • c_bas i) * c_bas t := by
          intro t
          rw [← sub_eq_zero, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
          have hterm : ∀ i : Fin m₀,
              c_bas t * (algebraMap F B (r.val i) • c_bas i) - (algebraMap F B (r.val i) • c_bas i) * c_bas t =
              ∑ k : Fin m₀, (algebraMap F B (r.val i * commC t i k)) • c_bas k := by
            intro i
            rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hcommC t i, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, map_mul]
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [← Finset.sum_smul, ← map_sum]
          have h0 : ∑ i : Fin m₀, r.val i * commC t i k = 0 := congrFun hr (t, k)
          rw [h0, map_zero, zero_smul]
        have hg_mem : g.val ∈ Submodule.span B (Set.range c_bas) := by
          rw [hc_span]; exact Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
        refine Submodule.span_induction
          (p := fun X _ => X * (∑ i : Fin m₀, algebraMap F B (r.val i) • c_bas i) =
            (∑ i : Fin m₀, algebraMap F B (r.val i) • c_bas i) * X)
          ?_ ?_ ?_ ?_ hg_mem
        · rintro _ ⟨t, rfl⟩; exact hc_comm t
        · simp
        · intro X Y _ _ hX hY; rw [Matrix.add_mul, Matrix.mul_add, hX, hY]
        · intro s X _ hX; rw [Matrix.smul_mul, Matrix.mul_smul, hX]
      have hmem : r.val ∈ Z_F ⊓ C_F := ⟨hr_Z, r.property⟩
      rw [hCF.inf_eq_bot] at hmem
      exact Subtype.ext hmem
    -- Obtain an `F`-linear left inverse `L_F : (Fin m₀ × Fin m₀ → F) →ₗ[F] C_F`
    obtain ⟨L_F, hLF⟩ := (T_F.comp C_F.subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hTF_inj)
    -- Apply `L_F` (extended to `Ev`) to `T_{Ev}(uC) = 0` to conclude `uC = 0`!
    have hTEv_zero : ∀ p : Fin m₀ × Fin m₀, ∑ i : Fin m₀, uC i * embF (commC p.1 i p.2) = 0 := by
      intro ⟨t, k⟩
      have hct := (hcomm_iff_c _).mp hcomm_C t
      rw [← sub_eq_zero, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib] at hct
      have hterm : ∀ i : Fin m₀,
          (coeV (V v)).mapMatrix (c_bas t) * (uC i • (coeV (V v)).mapMatrix (c_bas i)) -
          (uC i • (coeV (V v)).mapMatrix (c_bas i)) * (coeV (V v)).mapMatrix (c_bas t) =
          ∑ k' : Fin m₀, (uC i * embF (commC t i k')) • (coeV (V v)).mapMatrix (c_bas k') := by
        intro i
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← map_mul, ← map_mul, ← map_sub, hcommC t i,
          map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        ext a b
        simp only [embF, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
          Matrix.map_apply, RingHom.comp_apply, map_mul]
        ring
      simp_rw [hterm] at hct
      rw [Finset.sum_comm] at hct
      have hcomb : ∑ k' : Fin m₀, (∑ i : Fin m₀, uC i * embF (commC t i k')) •
          (coeV (V v)).mapMatrix (c_bas k') = 0 := by
        simpa [Finset.sum_smul] using hct
      exact Fintype.linearIndependent_iff.mp (hc_local v).1 _ hcomb k
    -- Now use `L_F ∘ T_F = id` on `C_F`: each column `colC j` satisfies `L_F (T_F (colC j)) = colC j`
    let colC : Fin m₀ → C_F := fun j => C_F.projectionOnto Z_F hCF.symm (Pi.single j (1 : F))
    ext i
    have hM_eq : ∀ j : Fin m₀, M_C i j =
        ∑ p : Fin m₀ × Fin m₀, (L_F (Pi.single p (1 : F))).val i * T_F (colC j).val p := by
      intro j
      have h1 := congrArg (fun x : C_F => x.val i) (LinearMap.congr_fun hLF (colC j))
      change (L_F (T_F (colC j).val)).val i = M_C i j at h1
      rw [← h1]
      have hexp : T_F (colC j).val = ∑ p : Fin m₀ × Fin m₀, T_F (colC j).val p • Pi.single p (1 : F) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hexp, map_sum]
      simp only [Submodule.coe_sum, Finset.sum_apply, map_smul, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    change (∑ j : Fin m₀, embF (M_C i j) * u j) = 0
    simp_rw [hM_eq, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hinner : (∑ j : Fin m₀, embF ((L_F (Pi.single p (1 : F))).val i * T_F (colC j).val p) * u j) =
        embF ((L_F (Pi.single p (1 : F))).val i) * (∑ l : Fin m₀, uC l * embF (commC p.1 l p.2)) := by
      simp only [map_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [T_F, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have huCl : uC l = ∑ j : Fin m₀, embF ((colC j).val l) * u j := rfl
      rw [huCl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hinner, hTEv_zero p, mul_zero]
  -- Now `u = uZ`, so `a'.val = ∑ j, u j • inc (zCol j)` with `u j ∈ base v` and `desc 1 (zCol j)`!
  have ha'_eq_Z : a'.val = ∑ j : Fin m₀, u j • (coeV (V v)).mapMatrix (zCol j) := by
    have h1 : a'.val = ∑ i : Fin m₀, uZ i • (coeV (V v)).mapMatrix (c_bas i) := by
      have h0 : a'.val = ∑ i : Fin m₀, u i • (coeV (V v)).mapMatrix (c_bas i) := hu_eq
      rw [h0, hu_split, huC_zero, add_zero]
    rw [h1]
    ext a b
    simp only [uZ, zCol, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, embF, RingHom.comp_apply,
      Finset.sum_mul]
    have hR : ∀ j : Fin m₀,
        u j * coeV (V v) (∑ i : Fin m₀, algebraMap F B (M_Z i j) * c_bas i a b) =
        ∑ i : Fin m₀, u j * (coeV (V v) (algebraMap F B (M_Z i j)) * coeV (V v) (c_bas i a b)) := fun j => by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul]
    simp_rw [hR]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [ha'_eq_Z]
  have hcont : Continuous (fun w : Fin m₀ → Ev => ∑ j : Fin m₀, w j • (coeV (V v)).mapMatrix (zCol j)) := by
    have hsum : ∀ (S_j : Finset (Fin m₀)),
        Continuous (fun w : Fin m₀ → Ev => ∑ j ∈ S_j, w j • (coeV (V v)).mapMatrix (zCol j)) := by
      intro S_j
      induction S_j using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert j S_j hj ih =>
        simp_rw [Finset.sum_insert hj]
        exact ((continuous_apply j).smul continuous_const).add ih
    exact hsum Finset.univ
  have hu_cl : u ∈ closure (Set.range fun f : Fin m₀ → F => fun j => coeV (V v) (algebraMap F B (f j))) := by
    rw [mem_closure_iff]
    intro U hUo huU
    obtain ⟨I_fin, t, ht, ht_sub⟩ := isOpen_pi_iff.mp hUo u huU
    have hpick : ∀ j : Fin m₀, ∃ y : F, j ∈ I_fin → coeV (V v) (algebraMap F B y) ∈ t j := by
      intro j
      by_cases hj : j ∈ I_fin
      · obtain ⟨_, ⟨hyt, y, rfl⟩⟩ := mem_closure_iff.mp (hu_base j) (t j) (ht j hj).1 (ht j hj).2
        exact ⟨y, fun _ => hyt⟩
      · exact ⟨0, fun h => (hj h).elim⟩
    choose f hf using hpick
    exact ⟨fun j => coeV (V v) (algebraMap F B (f j)), ht_sub fun j hj => hf j hj, ⟨f, rfl⟩⟩
  refine map_mem_closure (f := fun w : Fin m₀ → Ev => ∑ j : Fin m₀, w j • (coeV (V v)).mapMatrix (zCol j)) hcont hu_cl ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨∑ j : Fin m₀, algebraMap F B (f j) • zCol j, ⟨?_, ?_⟩, ?_⟩
  · intro a b
    rw [← mem_separableClosure_iff, Matrix.sum_apply]
    exact sum_mem fun j _ => mul_mem (IntermediateField.algebraMap_mem _ _)
      (mem_separableClosure_iff.mpr ((hzCol_desc1 j).1 a b))
  · intro g
    ext a b
    have h1 : ∀ j : Fin m₀, g (zCol j (σ g⁻¹ a) (σ g⁻¹ b)) = zCol j a b := fun j => by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) ((hzCol_desc1 j).2 g)
      simpa [Matrix.of_apply] using this
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, h1]
    exact Finset.sum_congr rfl fun j _ => by rw [g.commutes]
  · intro a b
    dsimp only
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    change _ = coeV (V v) (∑ j : Fin m₀, algebraMap F B (f j) * zCol j a b)
    simp only [map_sum, map_mul]

end InnerCentralizer

end
end V4ICCDL
