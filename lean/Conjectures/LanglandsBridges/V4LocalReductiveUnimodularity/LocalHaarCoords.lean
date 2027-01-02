import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalVanish
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalLie

/-!
Modular coordinate-chart helpers for `LocalHaar.lean`:
1. `val_sum_le` and `hex_nat_val`: basic valuation helpers.
2. `mul_zero_of_clear`: clearing denominators on `Q_F` in a small ball around `0`.
3. `structure_consts_full`: `F`-valued multiplication constants `μFull` for the Galois-fixed basis `eFull`.
4. `bilinear_coord_bounds`: quadratic error bounds for `wOf (x * y)`, `wOf x⁻¹`, and `wOf (x⁻¹ * y) - (wOf y - wOf x)`.
5. `conj_coord_bounds`: linear conjugation approximation `uOf (conj g x) = MgK.mulVec (uOf x) + O(exp (-(2*M - C_g)))`.
-/

namespace V4LRU.LocalHaarCoords
noncomputable section

open MvPolynomial
open scoped BigOperators Classical

lemma val_sum_le {R Γ α : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (S : Finset α) (f : α → R) (B : Γ)
    (hf : ∀ x ∈ S, v (f x) ≤ B) : v (∑ x ∈ S, f x) ≤ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact (v.map_add _ _).trans (max_le (hf x (Finset.mem_insert_self x S))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))

lemma hex_nat_val {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    (x : K) : ∃ m : ℕ, Valued.v x ≤ WithZero.exp (m : ℤ) := by
  cases hv : Valued.v x with
  | zero => exact ⟨0, by simp⟩
  | coe g => exact ⟨(Multiplicative.toAdd g).toNat, by
      change WithZero.exp (Multiplicative.toAdd g) ≤ WithZero.exp ((Multiplicative.toAdd g).toNat : ℤ)
      exact WithZero.exp_le_exp.mpr (Int.self_le_toNat _)⟩

lemma hex_nat_val_E {Ev Γv : Type*} [Field Ev] [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (harch : ∀ y : Ev, y ≠ 0 → ∃ k : ℕ, γ ^ k < Valued.v y ∧ Valued.v y < γ ^ (-(k : ℤ)))
    (x : Ev) : ∃ m : ℕ, Valued.v x ≤ γ ^ (-(m : ℤ)) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · obtain ⟨k, _, hk⟩ := harch x hx; exact ⟨k, hk.le⟩

/-- If `δ * h ∈ Ideal.span f` with `eval 0 δ ≠ 0` for every generator `h ∈ Ggen`, then on a
sufficiently small ball around `0` any zero of `f` kills all of `Q_F.map (map algebraMap)`. -/
lemma eval_QF_zero_of_clear {m r' s : ℕ} {F B K Ev Γv : Type}
    [Field F] [Field B] [Algebra F B] [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))]
    [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F B x))
    {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ k : ℤ, Valued.v x ≤ WithZero.exp k → Valued.v (ι x) ≤ γ ^ (-k))
    (harch : ∀ y : Ev, y ≠ 0 → ∃ k : ℕ, γ ^ k < Valued.v y ∧ Valued.v y < γ ^ (-(k : ℤ)))
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (Ggen : Finset (MvPolynomial (Fin m ⊕ Fin m) F))
    (hGgen : Q_F = Ideal.span (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F)))
    (hGgen_clear : ∀ h ∈ Ggen, ∃ δ : MvPolynomial (Fin m ⊕ Fin m) B,
      eval 0 δ ≠ 0 ∧
      δ * MvPolynomial.map (algebraMap F B) h ∈
        Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F B) (f k)))
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m)) :
    ∃ M_δ : ℕ, ∀ wK : Fin m ⊕ Fin m → K,
      (∀ z, Valued.v (wK z) ≤ WithZero.exp (-(M_δ : ℤ))) →
      (∀ b, eval (wK ∘ eqv) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F B)), eval₂ inc (ι ∘ wK) h = 0 := by
  classical
  have hδ_one : ∀ δ : MvPolynomial (Fin m ⊕ Fin m) B, eval 0 δ ≠ 0 →
      ∃ Mδ : ℕ, ∀ wK : Fin m ⊕ Fin m → K,
        (∀ z, Valued.v (wK z) ≤ WithZero.exp (-(Mδ : ℤ))) →
        eval₂ inc (ι ∘ wK) δ ≠ 0 := fun δ hδ0 => by
    have hne : inc (eval 0 δ) ≠ 0 := (map_ne_zero inc).mpr hδ0
    obtain ⟨k0, hk0_lo, _⟩ := harch (inc (eval 0 δ)) hne
    choose Nf hNf using fun α : (Fin m ⊕ Fin m) →₀ ℕ =>
      hex_nat_val_E hγ_pos hγ_lt1 harch (inc (δ.coeff α))
    let Cδ : ℕ := δ.support.sup Nf
    have hCδ : ∀ α ∈ δ.support, Valued.v (inc (δ.coeff α)) ≤ γ ^ (-(Cδ : ℤ)) := fun α hα =>
      (hNf α).trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
        have := Finset.le_sup (f := Nf) hα; omega))
    refine ⟨Cδ + k0 + 1, fun wK hw hzero => ?_⟩
    set M := Cδ + k0 + 1
    have hdiff : Valued.v (eval₂ inc (ι ∘ wK) δ - inc (eval 0 δ)) < Valued.v (inc (eval 0 δ)) := by
      have heq : eval₂ inc (ι ∘ wK) δ - inc (eval 0 δ) =
          ∑ α ∈ δ.support.filter (fun α => α ≠ 0),
            inc (δ.coeff α) * ∏ z : Fin m ⊕ Fin m, ι (wK z) ^ α z := by
        rw [eval₂_eq', eval_eq', map_sum]
        have h0_term : ∀ α ∈ δ.support,
            inc (δ.coeff α * ∏ z, (0 : Fin m ⊕ Fin m → B) z ^ α z) =
              if α = 0 then inc (δ.coeff 0) else 0 := fun α _ => by
          by_cases hα0 : α = 0
          · subst hα0; simp
          · rw [if_neg hα0]
            obtain ⟨z, hz⟩ := Finsupp.ne_iff.mp hα0
            rw [Finset.prod_eq_zero (Finset.mem_univ z) (by simp [show α z ≠ 0 from hz]), mul_zero, map_zero]
        rw [Finset.sum_congr rfl h0_term]
        have hsplit : δ.support = δ.support.filter (fun α => α = 0) ∪ δ.support.filter (fun α => α ≠ 0) := by
          ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
          Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have h1 : ∑ α ∈ δ.support.filter (fun α => α = 0),
            inc (δ.coeff α) * ∏ z, (ι ∘ wK) z ^ α z =
            ∑ α ∈ δ.support.filter (fun α => α = 0), if α = 0 then inc (δ.coeff 0) else 0 :=
          Finset.sum_congr rfl fun α hα => by rw [(Finset.mem_filter.mp hα).2]; simp
        have h2 : ∑ α ∈ δ.support.filter (fun α => α ≠ 0),
            (if α = 0 then inc (δ.coeff 0) else 0) = 0 :=
          Finset.sum_eq_zero fun α hα => if_neg (Finset.mem_filter.mp hα).2
        rw [h1, h2, add_zero]; simp only [add_sub_cancel_left]
        refine Finset.sum_congr (by ext α; simp only [Finset.mem_filter, Finset.mem_union]; tauto) fun _ _ => rfl
      rw [heq]
      refine (val_sum_le Valued.v _ _ (γ ^ (k0 : ℤ)) fun α hα => ?_).trans_lt (by rwa [zpow_natCast])
      obtain ⟨hαs, hα0⟩ := Finset.mem_filter.mp hα
      rw [map_mul, map_prod]
      obtain ⟨z0, hz0⟩ := Finsupp.ne_iff.mp hα0
      have hz0_ge : 1 ≤ α z0 := Nat.one_le_iff_ne_zero.mpr (by simpa using hz0)
      have hprod_le : ∏ z : Fin m ⊕ Fin m, Valued.v (ι (wK z) ^ α z) ≤ γ ^ (M : ℤ) := by
        have hle1 : ∀ z, Valued.v (ι (wK z) ^ α z) ≤ 1 := fun z => by
          rw [map_pow]
          have h1 : Valued.v (ι (wK z)) ≤ 1 :=
            (hι_bd (wK z) (-(M : ℤ)) (hw z)).trans (by
              have := zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (show (0 : ℤ) ≤ -(-(M : ℤ)) by omega)
              simpa using this)
          exact pow_le_one' h1 _
        calc ∏ z : Fin m ⊕ Fin m, Valued.v (ι (wK z) ^ α z)
            = Valued.v (ι (wK z0) ^ α z0) *
              ∏ z ∈ Finset.univ.erase z0, Valued.v (ι (wK z) ^ α z) :=
              (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)).symm
          _ ≤ Valued.v (ι (wK z0) ^ α z0) * 1 :=
              mul_le_mul' le_rfl (Finset.prod_le_one' fun z _ => hle1 z)
          _ = Valued.v (ι (wK z0)) ^ α z0 := by rw [mul_one, map_pow]
          _ ≤ Valued.v (ι (wK z0)) ^ 1 :=
              pow_le_pow_of_le_one zero_le' ((hι_bd (wK z0) (-(M : ℤ)) (hw z0)).trans (by
                have := zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (show (0 : ℤ) ≤ -(-(M : ℤ)) by omega)
                simpa using this)) hz0_ge
          _ ≤ γ ^ (M : ℤ) := by
              rw [pow_one]
              simpa using hι_bd (wK z0) (-(M : ℤ)) (hw z0)
      calc Valued.v (inc (δ.coeff α)) * ∏ z, Valued.v (ι (wK z) ^ α z)
          ≤ γ ^ (-(Cδ : ℤ)) * γ ^ (M : ℤ) := mul_le_mul' (hCδ α hαs) hprod_le
        _ = γ ^ (-(Cδ : ℤ) + (M : ℤ)) := (zpow_add₀ hγ_pos.ne' _ _).symm
        _ ≤ γ ^ (k0 : ℤ) := zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by dsimp [M]; omega)
    rw [hzero, zero_sub, Valued.v.map_neg] at hdiff
    exact lt_irrefl _ hdiff
  have hgen_M : ∀ h ∈ Ggen, ∃ Mh : ℕ, ∀ wK : Fin m ⊕ Fin m → K,
      (∀ z, Valued.v (wK z) ≤ WithZero.exp (-(Mh : ℤ))) →
      (∀ b, eval (wK ∘ eqv) (rename eqv.symm (MvPolynomial.map eF (f b))) = 0) →
      eval₂ inc (ι ∘ wK) (MvPolynomial.map (algebraMap F B) h) = 0 := fun h hh => by
    obtain ⟨δ, hδ0, hmem⟩ := hGgen_clear h hh
    obtain ⟨Mδ, hMδ⟩ := hδ_one δ hδ0
    refine ⟨Mδ, fun wK hw hf0 => ?_⟩
    have hkill : ∀ q ∈ Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F B) (f k)),
        eval₂ inc (ι ∘ wK) q = 0 := fun q hq =>
      Submodule.span_induction (by
        rintro _ ⟨b, rfl⟩
        have hb := congrArg ι (hf0 b)
        rw [map_zero, eval_rename, eval_map] at hb
        have heq_f : eval₂ inc (ι ∘ wK) (MvPolynomial.map (algebraMap F B) (f b)) =
            ι (eval₂ eF ((wK ∘ eqv) ∘ eqv.symm) (f b)) := by
          rw [eval₂_map, hom_eval₂]
          have hc : inc.comp (algebraMap F B) = ι.comp eF := RingHom.ext fun x => (hι_eF x).symm
          rw [hc]; congr 1; funext z; simp
        rwa [heq_f]) (eval₂_zero _ _) (fun _ _ _ _ h1 h2 => by rw [eval₂_add, h1, h2, add_zero])
        (fun a _ _ h1 => by rw [smul_eq_mul, eval₂_mul, h1, mul_zero]) hq
    have hmul := hkill _ hmem
    rw [eval₂_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (hMδ wK hw)
  choose Mfn hMfn using fun h : Ggen => hgen_M h.val h.property
  refine ⟨Finset.univ.sup Mfn, fun wK hw hf0 h hh => ?_⟩
  have hmap_span : Q_F.map (MvPolynomial.map (algebraMap F B)) =
      Ideal.span ((MvPolynomial.map (algebraMap F B)) '' (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F))) := by
    rw [hGgen, Ideal.map_span]
  rw [hmap_span] at hh
  refine Submodule.span_induction ?_ (eval₂_zero _ _)
    (fun _ _ _ _ h1 h2 => by rw [eval₂_add, h1, h2, add_zero])
    (fun a _ _ h1 => by rw [smul_eq_mul, eval₂_mul, h1, mul_zero]) hh
  rintro _ ⟨h0, hh0, rfl⟩
  exact hMfn ⟨h0, hh0⟩ wK (fun z => (hw z).trans (WithZero.exp_le_exp.mpr (by
    have := Finset.le_sup (f := Mfn) (Finset.mem_univ ⟨h0, hh0⟩); omega))) hf0

/-- Structure constants `μFull` over `F` for multiplying two elements of the Galois-fixed basis `eFull`. -/
lemma structure_consts_full {n dFull : ℕ} {F B : Type} [Field F] [Field B] [Algebra F B]
    [Normal F B]
    (L : IntermediateField F B) [FiniteDimensional F L] [IsGalois F L]
    (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n))
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) B)
    (heFull_L : ∀ k i j, eFull k i j ∈ L)
    (heFull_fix : ∀ k (g : B ≃ₐ[F] B),
      (Matrix.of fun i j => g (eFull k (σ g⁻¹ i) (σ g⁻¹ j))) = eFull k)
    (heFull_li : LinearIndependent L (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L)))
    (heFull_span : Submodule.span L (Set.range (fun k i j => (⟨eFull k i j, heFull_L k i j⟩ : L))) = ⊤) :
    ∃ μFull : Fin dFull → Fin dFull → Fin dFull → F,
      ∀ p q : Fin dFull, eFull p * eFull q = ∑ r : Fin dFull, algebraMap F B (μFull p q r) • eFull r := by
  classical
  let eFullL : Fin dFull → Matrix (Fin n) (Fin n) L := fun l i j => ⟨eFull l i j, heFull_L l i j⟩
  let bFL : Module.Basis (Fin dFull) L (Matrix (Fin n) (Fin n) L) :=
    Module.Basis.mk heFull_li (le_of_eq heFull_span.symm)
  have hmem_F : ∀ p q : Fin dFull, ∃ a : Fin dFull → F,
      eFull p * eFull q = ∑ r : Fin dFull, algebraMap F B (a r) • eFull r := fun p q => by
    let prodL : Matrix (Fin n) (Fin n) L := eFullL p * eFullL q
    let cL : Fin dFull → L := fun r => bFL.repr prodL r
    have hprod_eq : prodL = ∑ r, cL r • eFullL r := by
      have := (bFL.linearCombination_repr prodL).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      exact this.trans (Finset.sum_congr rfl fun r _ => by
        have hb : bFL r = eFullL r := Module.Basis.mk_apply heFull_li _ r; rw [hb])
    have hcF : ∀ r, ∃ a : F, algebraMap F L a = cL r := fun r => by
      have hmem : cL r ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := by
        intro ⟨gL, _⟩
        let g0 : B ≃ₐ[F] B := AlgEquiv.liftNormal gL B
        have hfix_mul : (Matrix.of fun i j => g0 ((eFull p * eFull q) (σ g0⁻¹ i) (σ g0⁻¹ j))) =
            eFull p * eFull q := by
          ext i j
          simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]
          rw [← Equiv.sum_comp (σ g0⁻¹)]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hp := congrFun (congrFun (heFull_fix p g0) i) t
          have hq := congrFun (congrFun (heFull_fix q g0) t) j
          simp only [Matrix.of_apply] at hp hq
          exact congrArg₂ (· * ·) hp hq
        have hsum : eFull p * eFull q = ∑ s, g0 (cL s).val • eFull s := by
          calc eFull p * eFull q
              = Matrix.of fun i j => g0 ((eFull p * eFull q) (σ g0⁻¹ i) (σ g0⁻¹ j)) := hfix_mul.symm
            _ = ∑ s, g0 (cL s).val • (Matrix.of fun i j => g0 (eFull s (σ g0⁻¹ i) (σ g0⁻¹ j))) := by
                ext i j
                have h := congrFun (congrFun hprod_eq (σ g0⁻¹ i)) (σ g0⁻¹ j)
                have hval : ((eFull p * eFull q) (σ g0⁻¹ i) (σ g0⁻¹ j)) =
                    ∑ s, (cL s).val * eFull s (σ g0⁻¹ i) (σ g0⁻¹ j) := by
                  have := congrArg (fun x : L => x.val) h
                  have hlhs : (prodL (σ g0⁻¹ i) (σ g0⁻¹ j)).val = (eFull p * eFull q) (σ g0⁻¹ i) (σ g0⁻¹ j) := by
                    change L.val (∑ t, eFullL p _ t * eFullL q t _) = _
                    simp [Matrix.mul_apply, map_sum, map_mul, eFullL]
                  have hrhs : ((∑ s, cL s • eFullL s) (σ g0⁻¹ i) (σ g0⁻¹ j)).val =
                      ∑ s, (cL s).val * eFull s (σ g0⁻¹ i) (σ g0⁻¹ j) := by
                    rw [Matrix.sum_apply]; change L.val (∑ s, cL s * eFullL s _ _) = _
                    simp [map_sum, map_mul, eFullL]
                  rwa [hlhs, hrhs] at this
                rw [Matrix.of_apply, hval, map_sum, Matrix.sum_apply]
                exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl
            _ = ∑ s, g0 (cL s).val • eFull s := Finset.sum_congr rfl fun s _ => by rw [heFull_fix s g0]
        have hdiff : ∑ s, (cL s - gL (cL s)) • eFullL s = 0 := by
          ext i j
          change ((∑ s, (cL s - gL (cL s)) • eFullL s) i j).val = 0
          have hl1 : (∑ s, cL s * eFullL s i j) = prodL i j := by
            have := congrFun (congrFun hprod_eq i) j; simpa [Matrix.sum_apply] using this.symm
          have hl2 : (∑ s, gL (cL s) * eFullL s i j) = prodL i j := by
            apply Subtype.ext
            have h1 : (∑ s, gL (cL s) * eFullL s i j).val = ∑ s, g0 (cL s).val * eFull s i j := by
              change L.val (∑ s, gL (cL s) * eFullL s i j) = _
              rw [map_sum]
              exact Finset.sum_congr rfl fun s _ => by
                rw [map_mul]
                exact congrArg (· * eFull s i j) (AlgEquiv.liftNormal_commutes gL B (cL s)).symm
            have h2 : (prodL i j).val = (eFull p * eFull q) i j := by
              change L.val (∑ t, eFullL p i t * eFullL q t j) = _
              simp [Matrix.mul_apply, map_sum, map_mul, eFullL]
            rw [h1, h2]
            simpa [Matrix.sum_apply] using (congrFun (congrFun hsum i) j).symm
          have h0 : (∑ s, (cL s - gL (cL s)) • eFullL s) i j = (0 : L) := by
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
              Finset.sum_sub_distrib, hl1, hl2, sub_self]
          exact congrArg Subtype.val h0
        exact (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp heFull_li _ hdiff r)).symm
      rw [IsGalois.fixedField_top] at hmem; exact hmem
    choose a ha using hcF
    refine ⟨a, ?_⟩
    ext i j
    have h := congrArg (fun x : L => x.val) (congrFun (congrFun hprod_eq i) j)
    have hlhs : (prodL i j).val = (eFull p * eFull q) i j := by
      change L.val (∑ t, eFullL p i t * eFullL q t j) = _
      simp [Matrix.mul_apply, map_sum, map_mul, eFullL]
    have hrhs : ((∑ r, cL r • eFullL r) i j).val = ∑ r, algebraMap F B (a r) * eFull r i j := by
      rw [Matrix.sum_apply]; change L.val (∑ r, cL r * eFullL r i j) = _
      simp [map_sum, map_mul, ← ha, eFullL]
    rw [hlhs, hrhs] at h
    exact h.trans (by
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [Matrix.smul_apply, smul_eq_mul])
  choose μFull hμFull using hmem_F
  exact ⟨μFull, hμFull⟩

/-- Bilinear multiplication, inversion, and left-difference coordinate bounds. -/
lemma bilinear_coord_bounds {H : Type*} [Group H]
    {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {m : ℕ}
    (d1 d2 : H → Fin m → K)
    (μ : Fin m → Fin m → Fin m → K)
    (hd1_mul : ∀ x y : H, ∀ j, d1 (x * y) j = d1 x j + d1 y j + ∑ k, ∑ l, μ k l j * d1 x k * d1 y l)
    (hd2_mul : ∀ x y : H, ∀ j, d2 (x * y) j = d2 y j + d2 x j + ∑ k, ∑ l, μ k l j * d2 y k * d2 x l)
    (hd_inv1 : ∀ x : H, d1 x⁻¹ = d2 x)
    (hd_inv2 : ∀ x : H, d2 x⁻¹ = d1 x)
    (hd_one : ∀ j, d1 1 j = 0 ∧ d2 1 j = 0) :
    let wOf : H → Fin m ⊕ Fin m → K := fun x => Sum.elim (d1 x) (d2 x)
    ∃ C_Q : ℕ,
      (∀ x y : H, ∀ M : ℕ,
        (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
        (∀ z, Valued.v (wOf y z) ≤ WithZero.exp (-(M : ℤ))) →
        ∀ z, Valued.v (wOf (x * y) z - wOf x z - wOf y z) ≤ WithZero.exp (-((M : ℤ) * 2 - C_Q))) ∧
      (∀ x : H, ∀ D : ℤ,
        (∀ z, Valued.v (wOf x z) ≤ WithZero.exp D) →
        ∀ z, Valued.v (wOf x⁻¹ z + wOf x z) ≤ WithZero.exp (2 * D + C_Q)) ∧
      (∀ x y : H, ∀ M : ℕ,
        (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
        (∀ z, Valued.v (wOf y z) ≤ WithZero.exp (-(M : ℤ))) →
        ∀ Δw : WithZero (Multiplicative ℤ),
        (∀ z, Valued.v (wOf y z - wOf x z) ≤ Δw) →
        ∀ z, Valued.v (wOf (x⁻¹ * y) z - (wOf y z - wOf x z)) ≤
          WithZero.exp (-((M : ℤ) - C_Q)) * Δw) := by
  classical
  intro wOf
  choose fnμ hfnμ using fun t : Fin m × Fin m × Fin m => hex_nat_val (μ t.1 t.2.1 t.2.2)
  let C_Q : ℕ := Finset.univ.sup fnμ
  have hCμ : ∀ k l j, Valued.v (μ k l j) ≤ WithZero.exp (C_Q : ℤ) := fun k l j =>
    (hfnμ (k, l, j)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := fnμ) (Finset.mem_univ (k, l, j))))
  have hbilin : ∀ (a b : Fin m → K) (Ba Bb : WithZero (Multiplicative ℤ)),
      (∀ k, Valued.v (a k) ≤ Ba) → (∀ l, Valued.v (b l) ≤ Bb) →
      ∀ j, Valued.v (∑ k, ∑ l, μ k l j * a k * b l) ≤ WithZero.exp (C_Q : ℤ) * (Ba * Bb) :=
    fun a b Ba Bb ha hb j =>
      val_sum_le Valued.v _ _ _ fun k _ => val_sum_le Valued.v _ _ _ fun l _ => by
        rw [map_mul, map_mul, mul_assoc]
        exact mul_le_mul' (hCμ k l j) (mul_le_mul' (ha k) (hb l))
  have hmul : ∀ x y : H, ∀ M : ℕ,
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (wOf y z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ z, Valued.v (wOf (x * y) z - wOf x z - wOf y z) ≤ WithZero.exp (-((M : ℤ) * 2 - C_Q)) :=
    fun x y M hx hy z => by
      have hbd : WithZero.exp (C_Q : ℤ) * (WithZero.exp (-(M : ℤ)) * WithZero.exp (-(M : ℤ))) =
          WithZero.exp (-((M : ℤ) * 2 - C_Q)) := by
        rw [← WithZero.exp_add, ← WithZero.exp_add]; congr 1; ring
      cases z with
      | inl j =>
        change Valued.v (d1 (x * y) j - d1 x j - d1 y j) ≤ _
        rw [hd1_mul x y j, show d1 x j + d1 y j + ∑ k, ∑ l, μ k l j * d1 x k * d1 y l - d1 x j - d1 y j =
            ∑ k, ∑ l, μ k l j * d1 x k * d1 y l by ring]
        exact (hbilin (d1 x) (d1 y) _ _ (fun k => hx (Sum.inl k)) (fun l => hy (Sum.inl l)) j).trans_eq hbd
      | inr j =>
        change Valued.v (d2 (x * y) j - d2 x j - d2 y j) ≤ _
        rw [hd2_mul x y j, show d2 y j + d2 x j + ∑ k, ∑ l, μ k l j * d2 y k * d2 x l - d2 x j - d2 y j =
            ∑ k, ∑ l, μ k l j * d2 y k * d2 x l by ring]
        exact (hbilin (d2 y) (d2 x) _ _ (fun k => hy (Sum.inr k)) (fun l => hx (Sum.inr l)) j).trans_eq hbd
  refine ⟨C_Q, hmul, fun x D hx z => ?_, fun x y M hx hy Δw hdw z => ?_⟩
  · have hbd : WithZero.exp (C_Q : ℤ) * (WithZero.exp D * WithZero.exp D) = WithZero.exp (2 * D + C_Q) := by
      rw [← WithZero.exp_add, ← WithZero.exp_add]; congr 1; ring
    have h0 : wOf 1 z = 0 := by cases z <;> simp [wOf, hd_one]
    have hsub : -(wOf x⁻¹ z + wOf x z) = wOf (x⁻¹ * x) z - wOf x⁻¹ z - wOf x z := by
      rw [inv_mul_cancel, h0]; ring
    rw [← Valued.v.map_neg, hsub]
    cases z with
    | inl j =>
      change Valued.v (d1 (x⁻¹ * x) j - d1 x⁻¹ j - d1 x j) ≤ _
      rw [hd1_mul x⁻¹ x j, show d1 x⁻¹ j + d1 x j + ∑ k, ∑ l, μ k l j * d1 x⁻¹ k * d1 x l - d1 x⁻¹ j - d1 x j =
          ∑ k, ∑ l, μ k l j * d1 x⁻¹ k * d1 x l by ring, hd_inv1]
      exact (hbilin (d2 x) (d1 x) _ _ (fun k => hx (Sum.inr k)) (fun l => hx (Sum.inl l)) j).trans_eq hbd
    | inr j =>
      change Valued.v (d2 (x⁻¹ * x) j - d2 x⁻¹ j - d2 x j) ≤ _
      rw [hd2_mul x⁻¹ x j, show d2 x j + d2 x⁻¹ j + ∑ k, ∑ l, μ k l j * d2 x k * d2 x⁻¹ l - d2 x⁻¹ j - d2 x j =
          ∑ k, ∑ l, μ k l j * d2 x k * d2 x⁻¹ l by ring, hd_inv2]
      exact (hbilin (d2 x) (d1 x) _ _ (fun k => hx (Sum.inr k)) (fun l => hx (Sum.inl l)) j).trans_eq hbd
  · have hbd : WithZero.exp (C_Q : ℤ) * (WithZero.exp (-(M : ℤ)) * Δw) =
        WithZero.exp (-((M : ℤ) - C_Q)) * Δw := by
      rw [← mul_assoc, ← WithZero.exp_add]; congr 2; ring
    cases z with
    | inl j =>
      have hxx : d2 x j + d1 x j + ∑ k, ∑ l, μ k l j * d2 x k * d1 x l = 0 := by
        have := hd1_mul x⁻¹ x j; rw [inv_mul_cancel, (hd_one j).1, hd_inv1] at this; exact this.symm
      change Valued.v (d1 (x⁻¹ * y) j - (d1 y j - d1 x j)) ≤ _
      rw [hd1_mul x⁻¹ y j, hd_inv1]
      have heq : d2 x j + d1 y j + ∑ k, ∑ l, μ k l j * d2 x k * d1 y l - (d1 y j - d1 x j) =
          ∑ k, ∑ l, μ k l j * d2 x k * (d1 y l - d1 x l) := by
        have hsub : ∑ k, ∑ l, μ k l j * d2 x k * (d1 y l - d1 x l) =
            (∑ k, ∑ l, μ k l j * d2 x k * d1 y l) - (∑ k, ∑ l, μ k l j * d2 x k * d1 x l) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hsub]; linear_combination hxx
      rw [heq]
      exact (hbilin (d2 x) (fun l => d1 y l - d1 x l) _ _
        (fun k => hx (Sum.inr k)) (fun l => hdw (Sum.inl l)) j).trans_eq hbd
    | inr j =>
      have hxx : d2 x j + d1 x j + ∑ k, ∑ l, μ k l j * d2 x k * d1 x l = 0 := by
        have := hd2_mul x⁻¹ x j; rw [inv_mul_cancel, (hd_one j).2, hd_inv2] at this; exact this.symm
      change Valued.v (d2 (x⁻¹ * y) j - (d2 y j - d2 x j)) ≤ _
      rw [hd2_mul x⁻¹ y j, hd_inv2]
      have heq : d2 y j + d1 x j + ∑ k, ∑ l, μ k l j * d2 y k * d1 x l - (d2 y j - d2 x j) =
          ∑ k, ∑ l, μ k l j * (d2 y k - d2 x k) * d1 x l := by
        have hsub : ∑ k, ∑ l, μ k l j * (d2 y k - d2 x k) * d1 x l =
            (∑ k, ∑ l, μ k l j * d2 y k * d1 x l) - (∑ k, ∑ l, μ k l j * d2 x k * d1 x l) := by
          simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
        rw [hsub]; linear_combination hxx
      rw [heq]
      exact (hbilin (fun k => d2 y k - d2 x k) (d1 x) _ _
        (fun k => hdw (Sum.inr k)) (fun l => hx (Sum.inl l)) j).trans_eq (by rw [mul_comm Δw]; exact hbd)

end
end V4LRU.LocalHaarCoords