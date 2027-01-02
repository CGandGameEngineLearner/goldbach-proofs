import Mathlib
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.ModelRays
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.IsoRoots

/-!
Construction of `Γ`-equivariant polynomial root subgroups `u_d : B → G`
for every root `d ∈ D`, directly from `Model B G w D` via
`PinLines.pinned_ray` and `IsoRoots.Reflections.full_ray`.
-/

namespace V4LRU.Roots
noncomputable section

open scoped BigOperators Classical
open PinLines PinBundle PinRigidity Orbit4 PinnedJet
open ResearchSupport.Defs.Ramanujan.C3 FL ST

private lemma ev_eq_imp_eq {r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    {a b : Fin r → ℤ} (heq : ∀ t : Fin r → Bˣ, wtEval a t = wtEval b t) : a = b := by
  funext k
  by_contra hne
  let m : ℤ := a k - b k
  have hm_ne : m ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
  have hpow : ∀ z : B, z ≠ 0 → z ^ m.natAbs = 1 := by
    intro z hz
    let t : Fin r → Bˣ := fun j => if j = k then Units.mk0 z hz else 1
    have ht := heq t
    have hev : ∀ x : Fin r → ℤ, wtEval x t = (Units.mk0 z hz) ^ x k := fun x => by
      unfold wtEval
      rw [Finset.prod_eq_single k]
      · simp [t]
      · intro j _ hj; simp [t, hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hev a, hev b] at ht
    have h1 : (Units.mk0 z hz) ^ m = 1 := by
      change (Units.mk0 z hz) ^ (a k - b k) = 1
      rw [zpow_sub, ht, mul_inv_cancel]
    have h2 : (Units.mk0 z hz) ^ m.natAbs = 1 := by
      rcases Int.natAbs_eq m with hme | hme
      · rw [hme] at h1; exact_mod_cast h1
      · rw [hme, zpow_neg, inv_eq_one] at h1; exact_mod_cast h1
    exact congrArg Units.val h2
  let poly : Polynomial B := Polynomial.X ^ m.natAbs - 1
  have hpoly_ne : poly ≠ 0 := by
    intro hz
    have hdeg := congrArg (fun f : Polynomial B => f.coeff m.natAbs) hz
    simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true,
      Polynomial.coeff_one, Polynomial.coeff_zero] at hdeg
    have h0 : m.natAbs ≠ 0 := hpos.ne'
    simp [h0] at hdeg
  have hfin : (Set.univ : Set B).Finite := by
    have hsub : (Set.univ : Set B) ⊆ insert (0 : B) (poly.roots.toFinset : Set B) := by
      intro z _
      by_cases hz : z = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hz)
      · refine Set.mem_insert_of_mem _ ?_
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne,
          Polynomial.IsRoot.def, poly, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
        exact hpow z hz
    exact ((poly.roots.toFinset.finite_toSet).insert 0).subset hsub
  exact Set.infinite_univ hfin

/-- Build the `TorusChart r G` associated with weights `w : Fin n → Fin r → ℤ`. -/
def mkTorusChart {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    (w : Fin n → Fin r → ℤ)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hmd : PinBundle.Model G w D) :
    TorusChart r G := by
  have hw_span := hmd.2.2.2.1
  have htor := hmd.2.2.2.2.1
  have hmax := hmd.2.2.2.2.2.1
  choose e_bas he_bas using fun k : Fin r =>
    hw_span (Pi.single (M := fun _ : Fin r => ℤ) k 1)
  let tFun : SplitPoints r B →* GLPoints n B :=
    { toFun := fun t =>
        ⟨Matrix.diagonal fun i => (∏ j : Fin r, t j ^ w i j).val,
         Matrix.diagonal fun i => (∏ j : Fin r, t j ^ (-w i j)).val,
         by
           rw [Matrix.diagonal_mul_diagonal]
           convert Matrix.diagonal_one using 2; funext i
           rw [← Units.val_mul, ← Finset.prod_mul_distrib]
           convert Units.val_one
           exact Finset.prod_eq_one fun j _ => by rw [← zpow_add, add_neg_cancel, zpow_zero],
         by
           rw [Matrix.diagonal_mul_diagonal]
           convert Matrix.diagonal_one using 2; funext i
           rw [← Units.val_mul, ← Finset.prod_mul_distrib]
           convert Units.val_one
           exact Finset.prod_eq_one fun j _ => by rw [← zpow_add, neg_add_cancel, zpow_zero]⟩
      map_one' := Units.ext (by simp [Matrix.diagonal_one])
      map_mul' := fun s t => Units.ext (by
        change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        rw [← Units.val_mul, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun j _ => mul_zpow (s j) (t j) (w i j)) }
  have ht_val : ∀ t, (tFun t).val = tor w t := fun _ => rfl
  have hinv_poly : ∀ k : Fin r, ∃ p : MvPolynomial (Bool × Fin n × Fin n) B,
      ∀ t : SplitPoints r B,
        MvPolynomial.eval (fun b => if b.1 then (tFun t).val b.2.1 b.2.2
          else ((tFun t)⁻¹).val b.2.1 b.2.2) p = (t k : B) := by
    intro k
    let fac : Fin n → MvPolynomial (Bool × Fin n × Fin n) B := fun i =>
      if 0 ≤ e_bas k i then MvPolynomial.X (true, i, i) ^ (e_bas k i).toNat
      else MvPolynomial.X (false, i, i) ^ (-e_bas k i).toNat
    refine ⟨∏ i : Fin n, fac i, fun t => ?_⟩
    rw [map_prod]
    have hterm : ∀ i : Fin n,
        MvPolynomial.eval (fun b => if b.1 then (tFun t).val b.2.1 b.2.2
          else ((tFun t)⁻¹).val b.2.1 b.2.2) (fac i) =
        ((∏ j : Fin r, t j ^ w i j) ^ e_bas k i : Bˣ).val := by
      intro i
      by_cases hnn : 0 ≤ e_bas k i
      · simp only [fac, if_pos hnn, map_pow, MvPolynomial.eval_X, ite_true, tFun,
          MonoidHom.coe_mk, OneHom.coe_mk]
        change (Matrix.diagonal fun l => (∏ j : Fin r, t j ^ w l j).val) i i ^
          (e_bas k i).toNat = _
        rw [Matrix.diagonal_apply_eq, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
          Int.toNat_of_nonneg hnn]
      · simp only [fac, ite_eq_right hnn, map_pow, MvPolynomial.eval_X, Bool.false_eq_true,
          ite_false, tFun, MonoidHom.coe_mk, OneHom.coe_mk]
        change ((Matrix.diagonal fun l => (∏ j : Fin r, t j ^ (-w l j)).val) i i) ^
          (-e_bas k i).toNat = _
        rw [Matrix.diagonal_apply_eq, ← Units.val_pow_eq_pow_val]
        congr 1
        have hpos : 0 ≤ -e_bas k i := by omega
        have hneg : (∏ j : Fin r, t j ^ (-w i j)) = (∏ j : Fin r, t j ^ w i j)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun j _ => zpow_neg (t j) (w i j)
        rw [hneg, ← zpow_natCast, Int.toNat_of_nonneg hpos, inv_zpow, zpow_neg, inv_inv]
    simp_rw [hterm]
    have hval_prod : ∀ {α : Type} (s : Finset α) (f : α → Bˣ),
        ∏ a ∈ s, (f a).val = (∏ a ∈ s, f a).val := by
      intro α s f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Units.val_mul]
    rw [hval_prod]
    congr 1
    -- ∏ i, (∏ j, t j ^ w i j) ^ e_bas k i = t k
    have hprod_zpow : ∀ {α : Type} (s : Finset α) (f : α → Bˣ) (m : ℤ),
        (∏ a ∈ s, f a) ^ m = ∏ a ∈ s, f a ^ m := by
      intro α s f m; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]
    have hzpow_sum : ∀ {α : Type} (s : Finset α) (u : Bˣ) (f : α → ℤ),
        u ^ (∑ a ∈ s, f a) = ∏ a ∈ s, u ^ f a := by
      intro α s u f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
    calc ∏ i : Fin n, (∏ j : Fin r, t j ^ w i j) ^ e_bas k i
        = ∏ i : Fin n, ∏ j : Fin r, t j ^ (e_bas k i * w i j) :=
          Finset.prod_congr rfl fun i _ => by
            rw [hprod_zpow]
            exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, mul_comm]
      _ = ∏ j : Fin r, ∏ i : Fin n, t j ^ (e_bas k i * w i j) := Finset.prod_comm
      _ = ∏ j : Fin r, t j ^ (∑ i : Fin n, e_bas k i * w i j) :=
          Finset.prod_congr rfl fun j _ => (hzpow_sum _ _ _).symm
      _ = ∏ j : Fin r, t j ^ Pi.single (M := fun _ : Fin r => ℤ) k 1 j :=
          Finset.prod_congr rfl fun j _ => by rw [he_bas k j]
      _ = t k := by
          rw [Finset.prod_eq_single k]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hk; exact absurd (Finset.mem_univ k) hk
  refine
    { t := tFun
      inside := by
        rintro _ ⟨t, rfl⟩
        obtain ⟨g, hgG, hgval⟩ := htor t
        exact (Units.ext hgval : g = tFun t) ▸ hgG
      injective := by
        intro s t heq
        funext k
        obtain ⟨p, hp⟩ := hinv_poly k
        have h1 := hp s; have h2 := hp t
        rw [heq] at h1
        exact Units.ext (h1.symm.trans h2)
      regular := fun i j => by
        by_cases hij : i = j
        · subst hij
          refine ⟨{w i}, fun _ => 1, fun t => ?_⟩
          simp [tFun, Matrix.diagonal_apply_eq, wtEval]
        · refine ⟨∅, 0, fun t => ?_⟩
          simp [tFun, Matrix.diagonal_apply_ne _ hij]
      inverse := hinv_poly
      maximal := fun g hg hcomm => by
        obtain ⟨t, ht⟩ := hmax g hg fun s => by
          have := hcomm s
          change g.val * (tFun s).val = (tFun s).val * g.val
          exact congrArg Units.val this
        exact ⟨t, Units.ext ht.symm⟩ }

/-- Every root `d ∈ D` admits a polynomial additive root subgroup `u : B → G`
with `T(t) u(x) T(t)⁻¹ = u(ev(t, d.1) * x)` and `Set.range u = posStream T G d.1`. -/
theorem exists_root_subgroup {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    (w : Fin n → Fin r → ℤ)
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hmd : PinBundle.Model G w D)
    (d : (Fin r → ℤ) × (Fin r → ℤ)) (hd : d ∈ D) :
    let T := mkTorusChart w D G hmd
    ∃ (u : B → G) (Y : Matrix (Fin n) (Fin n) B),
      RootMap T G d.1 (fun x => (u x).val) ∧
      Initial u Y ∧
      Set.range (fun x => (u x).val) = (posStream T G d.1 : Set (GLPoints n B)) ∧
      (∀ x : B, ∀ i j : Fin n,
        ((u x).val.val - 1) i j ≠ 0 → ∃ m : ℕ, 0 < m ∧ w i - w j = (m : ℤ) • d.1) := by
  intro T
  obtain ⟨⟨ha_ne, Y, hY⟩, _, _⟩ := (hmd.2.2.2.2.2.2 d.1 d.2).mp hd
  obtain ⟨u, hu, _, hinit⟩ := pinned_ray (T := T) hmd (fun _ => rfl) ha_ne hY
  have hgeom := geom hmd
  obtain ⟨B₀, hB₀, htB₀⟩ := borel_exists T hgeom.1 hgeom.2.1
  have hrange : Set.range (fun x => (u x).val) = (posStream T G d.1 : Set (GLPoints n B)) :=
    (reflection_exists hgeom T).full_ray hgeom hB₀ htB₀ hu
  refine ⟨u, Y, hu, hinit, hrange, ?_⟩
  -- Support of (u x - 1) is strictly in positive integer multiples m • d.1 (m ≥ 1)
  intro x i j hij
  obtain ⟨p, hp⟩ := hu.2.2.2.2.1 i j
  have hconj_entry : ∀ (t : SplitPoints r B) (z : B),
      (T.t t * (u z).val * (T.t t)⁻¹).val i j =
      (wtEval (w i - w j) t : B) * (u z).val.val i j := by
    intro t z
    have ht_v : (T.t t).val = Matrix.diagonal fun l => (∏ k : Fin r, t k ^ w l k).val := rfl
    have hti_v : ((T.t t)⁻¹).val = Matrix.diagonal fun l => (∏ k : Fin r, t k ^ (-w l k)).val := rfl
    change ((T.t t).val * (u z).val.val * ((T.t t)⁻¹).val) i j = _
    rw [ht_v, hti_v]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_assoc, mul_comm ((u z).val.val i j), ← mul_assoc, ← Units.val_mul]
    congr 2
    unfold wtEval
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by
      rw [← zpow_add, Pi.sub_apply, sub_eq_add_neg]
  have hconj : ∀ t : SplitPoints r B,
      (wtEval (w i - w j) t : B) * p.eval x = p.eval ((wtEval d.1 t : B) * x) := by
    intro t
    have h1 := congrArg (fun g : GLPoints n B => g.val i j) (hu.2.2.2.2.2.2 t x)
    rw [hconj_entry t x, hp, hp] at h1
    exact h1
  -- Match coefficients of p(x) = ∑ c_m x^m
  have hcoeff : ∀ m : ℕ, p.coeff m ≠ 0 → w i - w j = (m : ℤ) • d.1 := by
    intro m hm
    apply ev_eq_imp_eq (B := B)
    intro t
    have hpoly : Polynomial.C (wtEval (w i - w j) t : B) * p =
        p.comp (Polynomial.C (wtEval d.1 t : B) * Polynomial.X) := by
      apply Polynomial.funext; intro z
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_X]
      have h1 := congrArg (fun g : GLPoints n B => g.val i j) (hu.2.2.2.2.2.2 t z)
      rw [hconj_entry t z, hp, hp] at h1
      exact h1
    have hcm := congrArg (fun q : Polynomial B => q.coeff m) hpoly
    rw [Polynomial.coeff_C_mul] at hcm
    have hrhs : (p.comp (Polynomial.C (wtEval d.1 t : B) * Polynomial.X)).coeff m =
        (wtEval d.1 t : B) ^ m * p.coeff m := by
      rw [Polynomial.comp_C_mul_X_coeff, mul_comm]
    rw [hrhs] at hcm
    have heqB := mul_right_cancel₀ hm hcm
    refine Units.ext ?_
    have hsmul : wtEval ((m : ℤ) • d.1) t = wtEval d.1 t ^ m := by
      unfold wtEval
      rw [← zpow_natCast]
      have hprod_zpow : ∀ {α : Type} (s : Finset α) (f : α → Bˣ) (q : ℤ),
          (∏ a ∈ s, f a) ^ q = ∏ a ∈ s, f a ^ q := by
        intro α s f q; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]
      rw [hprod_zpow]
      exact Finset.prod_congr rfl fun k _ => by
        rw [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]
    rw [hsmul, Units.val_pow_eq_pow_val]
    exact heqB
  -- Since (u x - 1) i j ≠ 0, some nonzero term m ≥ 1 exists in p
  have hp0 : p.coeff 0 = (1 : Matrix (Fin n) (Fin n) B) i j := by
    have := hp 0; rw [hu.2.1, ← Polynomial.coeff_zero_eq_eval_zero] at this
    exact this.symm
  have hex : ∃ m : ℕ, 0 < m ∧ p.coeff m ≠ 0 := by
    by_contra hall; push Not at hall
    have : p.eval x = p.coeff 0 := by
      rw [Polynomial.eval_eq_sum_range]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; simp [hall m (Nat.pos_of_ne_zero hm)]
      · intro h0; simp at h0
    apply hij
    rw [Matrix.sub_apply, hp, this, hp0, sub_self]
  obtain ⟨m, hmpos, hcm⟩ := hex
  exact ⟨m, hmpos, hcoeff m hcm⟩

end
end V4LRU.Roots
