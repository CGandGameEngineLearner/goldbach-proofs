import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalHaarCoords
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart4

/-!
Conjugation matrix `MgK ∈ GL_{r'}(K)` with `|det MgK| = 1` and the linear conjugation
approximation `uOf (conj g x) = MgK.mulVec (uOf x) + O(exp (-(2*M - C_g)))` for `LocalHaar.lean`.
-/

namespace V4LRU.LocalHaarConj
noncomputable section

open MvPolynomial Topology
open scoped BigOperators Classical

/-- If `a, b ∈ lc` (closure of `F`-rational matrices under `inc`), then `a * b ∈ lc`. -/
lemma lc_mul {n : ℕ} {F B Ev : Type} [Field F] [Field B] [Algebra F B]
    [Field Ev] [TopologicalSpace Ev] [IsTopologicalRing Ev]
    (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)) (inc : B →+* Ev)
    {a b : Matrix (Fin n) (Fin n) Ev}
    (ha : a ∈ closure {M : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, M i j = inc (y i j)})
    (hb : b ∈ closure {M : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, M i j = inc (y i j)}) :
    a * b ∈ closure {M : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, M i j = inc (y i j)} := by
  let S := {M : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
    ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
    ∀ i j, M i j = inc (y i j)}
  have hS_mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    rintro _ ⟨x, ⟨hxsep, hxfix⟩, hx⟩ _ ⟨y, ⟨hysep, hyfix⟩, hy⟩
    refine ⟨x * y, ⟨fun i j => ?_, fun g0 i j => ?_⟩, fun i j => ?_⟩
    · rw [Matrix.mul_apply]
      have hsep_add : ∀ {u v : B}, IsSeparable F u → IsSeparable F v → IsSeparable F (u + v) :=
        fun hu hv => (separableClosure F B).add_mem hu hv
      have hsep_mul : ∀ {u v : B}, IsSeparable F u → IsSeparable F v → IsSeparable F (u * v) :=
        fun hu hv => (separableClosure F B).mul_mem hu hv
      exact (separableClosure F B).sum_mem fun t _ => hsep_mul (hxsep i t) (hysep t j)
    · simp only [Matrix.mul_apply, map_sum, map_mul]
      rw [← Equiv.sum_comp (σ g0)]
      exact Finset.sum_congr rfl fun t _ => congrArg₂ (· * ·) (hxfix g0 i t) (hyfix g0 t j)
    · simp only [Matrix.mul_apply, map_sum, map_mul, hx, hy]
  have hcont_sum : ∀ (fn : Fin n → Matrix (Fin n) (Fin n) Ev → Ev),
      (∀ t, Continuous (fn t)) → Continuous (fun z => ∑ t : Fin n, fn t z) := fun fn hfn => by
    have : ∀ T : Finset (Fin n), Continuous (fun z => ∑ t ∈ T, fn t z) := fun T => by
      induction T using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a T ha ih =>
        exact ((hfn a).add ih).congr fun z => (Finset.sum_insert ha (f := fun t => fn t z)).symm
    exact this Finset.univ
  have h1 : ∀ x ∈ S, x * b ∈ closure S := fun x hx => by
    have hcont : Continuous (fun z : Matrix (Fin n) (Fin n) Ev => x * z) :=
      continuous_matrix fun i j => by
        simp only [Matrix.mul_apply]
        exact hcont_sum (fun t z => x i t * z t j) fun t =>
          continuous_const.mul ((continuous_apply j).comp (continuous_apply t))
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hS_mul x hx y hy)
      (image_closure_subset_closure_image hcont ⟨b, hb, rfl⟩)
  have hcont2 : Continuous (fun z : Matrix (Fin n) (Fin n) Ev => z * b) :=
    continuous_matrix fun i j => by
      simp only [Matrix.mul_apply]
      exact hcont_sum (fun t z => z i t * b t j) fun t =>
        (continuous_apply_apply i t).mul continuous_const
  exact closure_mono (fun _ => id) (by
    rw [← closure_closure (s := S)]
    exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact h1 x hx)
      (image_closure_subset_closure_image hcont2 ⟨a, ha, rfl⟩))

/-- `v j` is `F`-rational and hence `(v j).map inc ∈ lc`. -/
lemma mem_lc_of_cCol {n m : ℕ} {F B Ev : Type} [Field F] [Field B] [Algebra F B] [Field Ev]
    [TopologicalSpace Ev]
    (L : IntermediateField F B) [FiniteDimensional F L] [IsGalois F L]
    (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)) (inc : B →+* Ev)
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_fix : ∀ k (g0 : B ≃ₐ[F] B),
      (Matrix.of fun i j => g0 (e k (σ g0⁻¹ i) (σ g0⁻¹ j))) = e k)
    (c : Fin m → F) :
    (∑ k : Fin m, algebraMap F B (c k) • e k).map inc ∈
      closure {M : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
        ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
        ∀ i j, M i j = inc (y i j)} := by
  haveI : Algebra.IsSeparable F L := IsGalois.to_isSeparable
  refine subset_closure ⟨∑ k, algebraMap F B (c k) • e k, ⟨fun i j => ?_, fun g0 i j => ?_⟩, fun _ _ => rfl⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (separableClosure F B).sum_mem fun k _ => (separableClosure F B).mul_mem ?_ ?_
    · exact (separableClosure F B).algebraMap_mem (c k)
    · have hs : IsSeparable F (⟨e k i j, he_L k i j⟩ : L) := Algebra.IsSeparable.isSeparable' _
      have hm : minpoly F (e k i j) = minpoly F (⟨e k i j, he_L k i j⟩ : L) :=
        minpoly.algHom_eq L.val L.val.injective ⟨e k i j, he_L k i j⟩
      change (minpoly F (e k i j)).Separable; rw [hm]; exact hs
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, AlgEquiv.commutes]
    refine Finset.sum_congr rfl fun k _ => congrArg (algebraMap F B (c k) * ·) ?_
    have h := congrFun (congrFun (he_fix k g0) (σ g0 i)) (σ g0 j)
    have hi : σ g0⁻¹ (σ g0 i) = i := by
      change (σ g0⁻¹ * σ g0) i = i; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    have hj : σ g0⁻¹ (σ g0 j) = j := by
      change (σ g0⁻¹ * σ g0) j = j; rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [Matrix.of_apply, hi, hj] at h; exact h.symm

/-- Descent of the adjoint matrix `Mg` from `Ev` to a unit `MgK ∈ GL_{r'}(K)` with `|det MgK| = 1`. -/
lemma desc_ad_matrix {n m r' dFull : ℕ} {F B K Ev : Type}
    [Field F] [Field B] [Algebra F B] [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))]
    [TopologicalSpace Ev] [IsTopologicalRing Ev]
    (L : IntermediateField F B) [FiniteDimensional F L] [IsGalois F L]
    (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)) (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F B x))
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_fix : ∀ k (g0 : B ≃ₐ[F] B),
      (Matrix.of fun i j => g0 (e k (σ g0⁻¹ i) (σ g0⁻¹ j))) = e k)
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) B)
    (A_mat P_mat : Matrix (Fin m) (Fin dFull) F)
    (he_to_full : ∀ k, e k = ∑ l, algebraMap F B (A_mat k l) • eFull l)
    (hproj_e_Ev : ∀ (c : Fin dFull → K) (M : Matrix (Fin n) (Fin n) Ev),
      (∃ d : Fin m → Ev, M = ∑ j, d j • (e j).map inc) →
      M = ∑ l, ι (c l) • (eFull l).map inc →
      ∃ d : Fin m → K, M = ∑ j, ι (d j) • (e j).map inc ∧ ∀ j, d j = ∑ l, eF (P_mat j l) * c l)
    (hlc_iff : ∀ M : Matrix (Fin n) (Fin n) Ev,
      M ∈ closure {a : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
        ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
        ∀ i j, a i j = inc (y i j)} →
      ∃ c : Fin dFull → K, M = ∑ l, ι (c l) • (eFull l).map inc)
    (eqv : (Fin r' ⊕ Fin (m + m - r')) ≃ (Fin m ⊕ Fin m))
    (cCol : Fin r' → Fin m ⊕ Fin m → F)
    (hcCol_neg : ∀ j k, cCol j (Sum.inr k) = -cCol j (Sum.inl k))
    (coeffE_L : Fin m → Matrix (Fin n) (Fin n) L)
    (hdual_e : ∀ k l, ∑ i, ∑ j, (coeffE_L k i j).val * e l i j = if l = k then 1 else 0)
    (ℓ : Fin r' → Matrix (Fin n) (Fin n) B →ₗ[B] B)
    (hℓ_eq : ∀ i M, ℓ i M = match eqv (Sum.inl i) with
      | Sum.inl k => ∑ a, ∑ b, (coeffE_L k a b).val * M a b
      | Sum.inr k => -∑ a, ∑ b, (coeffE_L k a b).val * M a b)
    (hdual : ∀ i j, ℓ i (∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k) = if j = i then 1 else 0)
    (g : (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hg_lc : g.val ∈ closure {a : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, a i j = inc (y i j)})
    (hginv_lc : g.inv ∈ closure {a : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, a i j = inc (y i j)})
    (Mg MgInv : Matrix (Fin r') (Fin r') Ev)
    (hMg_det : Mg.det = 1)
    (hMg_eq : ∀ j, g.val * (∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k).map inc * g.inv =
      ∑ i, Mg i j • (∑ k, algebraMap F B (cCol i (Sum.inl k)) • e k).map inc)
    (hMgInv_eq : ∀ j, g.inv * (∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k).map inc * g.val =
      ∑ i, MgInv i j • (∑ k, algebraMap F B (cCol i (Sum.inl k)) • e k).map inc) :
    ∃ MgK : (Matrix (Fin r') (Fin r') K)ˣ,
      MgK.val.map ι = Mg ∧ MgK.inv.map ι = MgInv ∧ Valued.v MgK.val.det = 1 := by
  classical
  let v : Fin r' → Matrix (Fin n) (Fin n) B := fun j => ∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k
  let eEv : Fin m → Matrix (Fin n) (Fin n) Ev := fun k => (e k).map inc
  let vEv : Fin r' → Matrix (Fin n) (Fin n) Ev := fun j => (v j).map inc
  have hℓ_ev : ∀ i j, ∑ a, ∑ b, inc (ℓ i (Matrix.single a b 1)) * vEv j a b = if j = i then 1 else 0 := by
    intro i j
    have h := congrArg inc (hdual i j)
    have hdecomp : v j = ∑ a, ∑ b, v j a b • Matrix.single a b (1 : B) := by
      ext a b; rw [Matrix.sum_apply, Finset.sum_eq_single a]
      · rw [Matrix.sum_apply, Finset.sum_eq_single b]; · simp
        · intro b' _ hb'; simp [hb']
        · intro h0; exact absurd (Finset.mem_univ b) h0
      · intro a' _ ha'; rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun b' _ => by simp [ha']
      · intro h0; exact absurd (Finset.mem_univ a) h0
    conv_rhs => rw [show (if j = i then (1 : Ev) else 0) = inc (if j = i then 1 else 0) by
      by_cases hij : j = i <;> simp [hij]]
    have hℓ_d : ℓ i (v j) = ∑ a, ∑ b, v j a b * ℓ i (Matrix.single a b 1) := by
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [← h, hℓ_d, map_sum]; simp_rw [map_sum, map_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hcoord_v : ∀ (c : Fin r' → Ev) (i : Fin r'),
      ∑ a, ∑ b, inc (ℓ i (Matrix.single a b 1)) * (∑ j, c j • vEv j) a b = c i := fun c i => by
    calc _ = ∑ j, c j * ∑ a, ∑ b, inc (ℓ i (Matrix.single a b 1)) * vEv j a b := by
          simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          trans ∑ a, ∑ j, ∑ b, inc (ℓ i (Matrix.single a b 1)) * (c j * vEv j a b)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
      _ = c i := by simp_rw [hℓ_ev i]; simp
  have hdesc_M : ∀ (M : Matrix (Fin r') (Fin r') Ev),
      (∀ j, (∑ i, M i j • vEv i) ∈ closure {a : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
        ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g0 : B ≃ₐ[F] B, ∀ i j, y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
        ∀ i j, a i j = inc (y i j)}) →
      ∃ MK : Matrix (Fin r') (Fin r') K, MK.map ι = M := fun M hM_lc => by
    have hent : ∀ i j, ∃ x : K, ι x = M i j := fun i j => by
      obtain ⟨c, hc⟩ := hlc_iff _ (hM_lc j)
      have hspan : ∃ d : Fin m → Ev, (∑ i', M i' j • vEv i') = ∑ k, d k • eEv k := by
        refine ⟨fun k => ∑ i', M i' j * inc (algebraMap F B (cCol i' (Sum.inl k))), ?_⟩
        ext a b
        simp only [vEv, v, eEv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      obtain ⟨d, hd, _⟩ := hproj_e_Ev c _ hspan hc
      have hMij : M i j = match eqv (Sum.inl i) with | Sum.inl k => ι (d k) | Sum.inr k => -ι (d k) := by
        have h1 := (hcoord_v (fun i' => M i' j) i).symm
        rw [h1, hd]
        have hcoeff_k : ∀ k : Fin m, ∑ a, ∑ b, inc (coeffE_L k a b).val * (∑ l, ι (d l) • eEv l) a b = ι (d k) :=
          fun k => by
            calc _ = ∑ l, ι (d l) * inc (∑ a, ∑ b, (coeffE_L k a b).val * e l a b) := by
                  simp_rw [eEv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
                    map_sum, map_mul, Finset.mul_sum]
                  trans ∑ a, ∑ l, ∑ b, inc (coeffE_L k a b).val * (ι (d l) * inc (e l a b))
                  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  · rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => by ring
              _ = ι (d k) := by
                  simp_rw [hdual_e k]
                  rw [Finset.sum_eq_single k]; · simp
                  · intro l _ hl; simp [hl]
                  · intro h0; exact absurd (Finset.mem_univ k) h0
        have hℓ_s : ∀ a b, ℓ i (Matrix.single a b 1) = match eqv (Sum.inl i) with
            | Sum.inl k => (coeffE_L k a b).val | Sum.inr k => -(coeffE_L k a b).val := fun a b => by
          rw [hℓ_eq i (Matrix.single a b 1)]
          cases he : eqv (Sum.inl i) with
          | inl k =>
            dsimp only
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]; · simp
              · intro b' _ hb'; simp [Matrix.single_apply, hb'.symm]
              · intro h0; exact absurd (Finset.mem_univ b) h0
            · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [Matrix.single_apply, ha'.symm]
            · intro h0; exact absurd (Finset.mem_univ a) h0
          | inr k =>
            dsimp only
            congr 1; rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]; · simp
              · intro b' _ hb'; simp [Matrix.single_apply, hb'.symm]
              · intro h0; exact absurd (Finset.mem_univ b) h0
            · intro a' _ ha'; exact Finset.sum_eq_zero fun b' _ => by simp [Matrix.single_apply, ha'.symm]
            · intro h0; exact absurd (Finset.mem_univ a) h0
        simp_rw [hℓ_s]
        cases eqv (Sum.inl i) with
        | inl k => exact hcoeff_k k
        | inr k =>
          simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
          exact congrArg Neg.neg (hcoeff_k k)
      cases he : eqv (Sum.inl i) with
      | inl k => rw [he] at hMij; exact ⟨d k, hMij.symm⟩
      | inr k => rw [he] at hMij; exact ⟨-d k, by rw [map_neg]; exact hMij.symm⟩
    choose MK hMK using hent
    exact ⟨Matrix.of MK, Matrix.ext fun i j => hMK i j⟩
  obtain ⟨MK, hMK⟩ := hdesc_M Mg fun j => by
    rw [← hMg_eq j]
    exact lc_mul σ inc (lc_mul σ inc hg_lc (mem_lc_of_cCol L σ inc e he_L he_fix (fun k => cCol j (Sum.inl k)))) hginv_lc
  obtain ⟨MInvK, hMInvK⟩ := hdesc_M MgInv fun j => by
    rw [← hMgInv_eq j]
    exact lc_mul σ inc (lc_mul σ inc hginv_lc (mem_lc_of_cCol L σ inc e he_L he_fix (fun k => cCol j (Sum.inl k)))) hg_lc
  have h12 : MK * MInvK = 1 := by
    ext i j; apply ι.injective
    have hmul : (Mg * MgInv) i j = (1 : Matrix (Fin r') (Fin r') Ev) i j := by
      have hv_eq : ∑ l, (Mg * MgInv) l j • vEv l = vEv j := by
        calc ∑ l, (Mg * MgInv) l j • vEv l
            = ∑ t, MgInv t j • ∑ l, Mg l t • vEv l := by
              simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
          _ = g.val * (∑ t, MgInv t j • vEv t) * g.inv := by
              have hs : ∑ t, MgInv t j • ∑ l, Mg l t • vEv l =
                  ∑ t, MgInv t j • (g.val * vEv t * g.inv) :=
                Finset.sum_congr rfl fun t _ => by rw [← hMg_eq t]
              rw [hs]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = g.val * (g.inv * vEv j * g.val) * g.inv := by rw [← hMgInv_eq j]
          _ = (g.val * g.inv) * vEv j * (g.val * g.inv) := by simp only [Matrix.mul_assoc]
          _ = vEv j := by rw [g.val_inv, Matrix.one_mul, Matrix.mul_one]
      have h := (hcoord_v (fun l => (Mg * MgInv) l j) i).symm
      rw [h, hv_eq, hℓ_ev i j]; simp [Matrix.one_apply, eq_comm]
    have hm : (MK * MInvK).map ι = Mg * MgInv := by rw [Matrix.map_mul, hMK, hMInvK]
    have := congrFun (congrFun hm i) j
    rw [Matrix.map_apply] at this
    rw [this, hmul]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h21 : MInvK * MK = 1 := by
    ext i j; apply ι.injective
    have hmul : (MgInv * Mg) i j = (1 : Matrix (Fin r') (Fin r') Ev) i j := by
      have hv_eq : ∑ l, (MgInv * Mg) l j • vEv l = vEv j := by
        calc ∑ l, (MgInv * Mg) l j • vEv l
            = ∑ t, Mg t j • ∑ l, MgInv l t • vEv l := by
              simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
          _ = g.inv * (∑ t, Mg t j • vEv t) * g.val := by
              have hs : ∑ t, Mg t j • ∑ l, MgInv l t • vEv l =
                  ∑ t, Mg t j • (g.inv * vEv t * g.val) :=
                Finset.sum_congr rfl fun t _ => by rw [← hMgInv_eq t]
              rw [hs]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = g.inv * (g.val * vEv j * g.inv) * g.val := by rw [← hMg_eq j]
          _ = (g.inv * g.val) * vEv j * (g.inv * g.val) := by simp only [Matrix.mul_assoc]
          _ = vEv j := by rw [g.inv_val, Matrix.one_mul, Matrix.mul_one]
      have h := (hcoord_v (fun l => (MgInv * Mg) l j) i).symm
      rw [h, hv_eq, hℓ_ev i j]; simp [Matrix.one_apply, eq_comm]
    have hm : (MInvK * MK).map ι = MgInv * Mg := by rw [Matrix.map_mul, hMK, hMInvK]
    have := congrFun (congrFun hm i) j
    rw [Matrix.map_apply] at this
    rw [this, hmul]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hdet1 : MK.det = 1 := ι.injective (by
    rw [map_one]
    have : ι MK.det = (MK.map ι).det := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [this, hMK, hMg_det])
  exact ⟨⟨MK, MInvK, h12, h21⟩, hMK, hMInvK, by rw [hdet1, map_one]⟩

/-- Linear approximation of `uOf (conj g x)` by `MgK.val.mulVec (uOf x)` and `wOf (conj g x)` bound. -/
lemma conj_coord_bounds {H : Type*} [Group H]
    {n m r' s dFull : ℕ} {F B K Ev Γv : Type}
    [Field F] [Field B] [Algebra F B] [Field K] [Field Ev]
    [Valued K (WithZero (Multiplicative ℤ))]
    [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F B x))
    {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hval_iff : ∀ x : K, ∀ k : ℤ, Valued.v (ι x) ≤ γ ^ (-k) ↔ Valued.v x ≤ WithZero.exp k)
    (harch : ∀ y : Ev, y ≠ 0 → ∃ k : ℕ, γ ^ k < Valued.v y ∧ Valued.v y < γ ^ (-(k : ℤ)))
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) B)
    (coeffEv : Fin dFull → Matrix (Fin n) (Fin n) Ev)
    (A_mat P_mat : Matrix (Fin m) (Fin dFull) F)
    (he_to_full : ∀ k, e k = ∑ l, algebraMap F B (A_mat k l) • eFull l)
    (hPA : ∀ j k, ∑ l, P_mat j l * A_mat k l = if j = k then 1 else 0)
    (hdual_Ev : ∀ k l, ∑ a, ∑ b, coeffEv k a b * ((eFull l).map inc) a b = if l = k then 1 else 0)
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (J0F : Matrix (Fin s) (Fin s) F)
    (hJ0F_def : ∀ b a, J0F b a = eval 0 (pderiv (eqv (Sum.inr a)) (f b)))
    (hf0 : ∀ b, eval 0 (f b) = 0)
    (cCol : Fin r' → Fin m ⊕ Fin m → F)
    (hcCol_inl : ∀ j i, cCol j (eqv (Sum.inl i)) = if i = j then 1 else 0)
    (hcCol_inr : ∀ j a, cCol j (eqv (Sum.inr a)) = -∑ b, J0F⁻¹ a b * eval 0 (pderiv (eqv (Sum.inl j)) (f b)))
    (hcCol_neg : ∀ j k, cCol j (Sum.inr k) = -cCol j (Sum.inl k))
    (valH : H → (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hvalH_mul : ∀ x y, valH (x * y) = valH x * valH y)
    (hvalH_inv : ∀ x, valH x⁻¹ = (valH x)⁻¹)
    (c1Of c2Of : H → Fin dFull → K)
    (hc1_def : ∀ x l, ι (c1Of x l) = ∑ a, ∑ b, coeffEv l a b * ((valH x).val - 1) a b)
    (hc2_def : ∀ x l, ι (c2Of x l) = ∑ a, ∑ b, coeffEv l a b * ((valH x).inv - 1) a b)
    (d1Of d2Of : H → Fin m → K)
    (hd1_def : ∀ x k, d1Of x k = ∑ l, eF (P_mat k l) * c1Of x l)
    (hd2_def : ∀ x k, d2Of x k = ∑ l, eF (P_mat k l) * c2Of x l)
    (hd1_eq : ∀ x, (valH x).val - 1 = ∑ k, ι (d1Of x k) • (e k).map inc)
    (hd2_eq : ∀ x, (valH x).inv - 1 = ∑ k, ι (d2Of x k) • (e k).map inc)
    (M_lin C_lin C_inv : ℕ)
    (hlin : ∀ x : H, ∀ M : ℕ, M_lin ≤ M →
      (∀ z, Valued.v (Sum.elim (d1Of x) (d2Of x) z) ≤ WithZero.exp (-(M : ℤ))) →
      let fK := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
      let J0K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
      let uOf := fun i => Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inl i))
      let v1 := fun a => eval uOf (-∑ b, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
      ∀ a, Valued.v (Sum.elim (d1Of x) (d2Of x) (eqv (Sum.inr a)) - v1 a) ≤
        WithZero.exp (-((M : ℤ) * 2 - C_lin)))
    (hinv_bd : ∀ x : H, ∀ D : ℤ,
      (∀ z, Valued.v (Sum.elim (d1Of x) (d2Of x) z) ≤ WithZero.exp D) →
      ∀ k, Valued.v (d2Of x k + d1Of x k) ≤ WithZero.exp (2 * D + C_inv))
    (g : H) (MgK : Matrix (Fin r') (Fin r') K)
    (hMg_eq : ∀ j, (valH g).val * (∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k).map inc * (valH g).inv =
      ∑ i, ι (MgK i j) • (∑ k, algebraMap F B (cCol i (Sum.inl k)) • e k).map inc) :
    let wOf : H → Fin m ⊕ Fin m → K := fun x => Sum.elim (d1Of x) (d2Of x)
    let uOf : H → Fin r' → K := fun x i => wOf x (eqv (Sum.inl i))
    ∃ C_g : ℕ, ∀ x : H, ∀ M : ℕ, M_lin ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      (∀ z, Valued.v (wOf (MulAut.conj g x) z) ≤ WithZero.exp (-((M : ℤ) - C_g))) ∧
      (∀ i, Valued.v (uOf (MulAut.conj g x) i - MgK.mulVec (uOf x) i) ≤
        WithZero.exp (-((M : ℤ) * 2 - C_g))) := by
  classical
  intro wOf uOf
  -- Bound valuation of entries of g.val, g.inv, e, coeffEv, P_mat, cCol, MgK
  have hb_E : ∀ t : Ev, ∃ N : ℕ, Valued.v t ≤ γ ^ (-(N : ℤ)) :=
    V4LRU.LocalHaarCoords.hex_nat_val_E hγ_pos hγ_lt1 harch
  choose Ng1 hNg1 using fun t : Fin n × Fin n => hb_E ((valH g).val t.1 t.2)
  choose Ng2 hNg2 using fun t : Fin n × Fin n => hb_E ((valH g).inv t.1 t.2)
  choose Ne_bd hNe using fun t : Fin m × Fin n × Fin n => hb_E (inc (e t.1 t.2.1 t.2.2))
  choose Nc hNc using fun t : Fin dFull × Fin n × Fin n => hb_E (coeffEv t.1 t.2.1 t.2.2)
  choose NP hNP using fun t : Fin m × Fin dFull => V4LRU.LocalHaarCoords.hex_nat_val (eF (P_mat t.1 t.2))
  choose NcC hNcC using fun t : Fin r' × (Fin m ⊕ Fin m) => V4LRU.LocalHaarCoords.hex_nat_val (eF (cCol t.1 t.2))
  let CgE : ℕ := max (Finset.univ.sup Ng1) (Finset.univ.sup Ng2)
  let CeE : ℕ := Finset.univ.sup Ne_bd
  let CcE : ℕ := Finset.univ.sup Nc
  let CP : ℕ := Finset.univ.sup NP
  let CcC : ℕ := Finset.univ.sup NcC
  have hCg1 : ∀ a b, Valued.v ((valH g).val a b) ≤ γ ^ (-(CgE : ℤ)) := fun a b =>
    (hNg1 (a, b)).trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
      have := Finset.le_sup (f := Ng1) (Finset.mem_univ (a, b)); omega))
  have hCg2 : ∀ a b, Valued.v ((valH g).inv a b) ≤ γ ^ (-(CgE : ℤ)) := fun a b =>
    (hNg2 (a, b)).trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
      have := Finset.le_sup (f := Ng2) (Finset.mem_univ (a, b)); omega))
  have hCe : ∀ k a b, Valued.v (inc (e k a b)) ≤ γ ^ (-(CeE : ℤ)) := fun k a b =>
    (hNe (k, a, b)).trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
      have := Finset.le_sup (f := Ne_bd) (Finset.mem_univ (k, a, b)); omega))
  have hCc : ∀ l a b, Valued.v (coeffEv l a b) ≤ γ ^ (-(CcE : ℤ)) := fun l a b =>
    (hNc (l, a, b)).trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
      have := Finset.le_sup (f := Nc) (Finset.mem_univ (l, a, b)); omega))
  have hCP : ∀ k l, Valued.v (eF (P_mat k l)) ≤ WithZero.exp (CP : ℤ) := fun k l =>
    (hNP (k, l)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := NP) (Finset.mem_univ (k, l))))
  have hCcC : ∀ j z, Valued.v (eF (cCol j z)) ≤ WithZero.exp (CcC : ℤ) := fun j z =>
    (hNcC (j, z)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := NcC) (Finset.mem_univ (j, z))))
  -- Bound linear approximation error of v1(u) - ∑ j, u j * eF (cCol j (eqv (inr a)))
  let fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
  let J0K : Matrix (Fin s) (Fin s) K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
  let vLin : Fin s → MvPolynomial (Fin r') K := fun a =>
    -∑ b, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b)
  let vPure : Fin s → MvPolynomial (Fin r') K := fun a =>
    ∑ j : Fin r', C (eF (cCol j (eqv (Sum.inr a)))) * X j
  have hJ0K_eq : J0K = J0F.map eF := by
    ext b a; rw [Matrix.map_apply, hJ0F_def b a]
    change eval 0 (pderiv (Sum.inr a) (rename eqv.symm (MvPolynomial.map eF (f b)))) = _
    have hdir : ∀ (q : MvPolynomial (Fin m ⊕ Fin m) F) (z : Fin r' ⊕ Fin s),
        eval 0 (pderiv z (rename eqv.symm (MvPolynomial.map eF q))) =
        eF (eval 0 (pderiv (eqv z) q)) := fun q z => by
      rw [eval_zero, eval_zero, constantCoeff_eq, constantCoeff_eq, coeff_pderiv, coeff_pderiv,
        zero_add, zero_add]
      have h0 : (0 : (Fin r' ⊕ Fin s) →₀ ℕ) z = 0 := rfl
      have h0' : (0 : (Fin m ⊕ Fin m) →₀ ℕ) (eqv z) = 0 := rfl
      rw [h0, h0']; simp only [Nat.cast_zero, zero_add, mul_one]
      have hren : (rename eqv.symm (MvPolynomial.map eF q)).coeff (Finsupp.single z 1) =
          (MvPolynomial.map eF q).coeff (Finsupp.single (eqv z) 1) := by
        have hmap : Finsupp.single (eqv z) 1 = Finsupp.mapDomain eqv (Finsupp.single z 1) := by
          simp [Finsupp.mapDomain_single]
        rw [hmap]
        have := coeff_rename_mapDomain eqv.symm (eqv.symm.injective) (MvPolynomial.map eF q)
          (Finsupp.single (eqv z) 1)
        simpa [Finsupp.mapDomain_single] using this
      rw [hren, coeff_map]
    rw [hdir]
  have hdiff_v_mem : ∀ a : Fin s, vLin a - vPure a ∈ ICCDL.powIdeal K r' 2 := fun a => by
    have hpure_eq : vPure a = -∑ b : Fin s, C (J0K⁻¹ a b) *
        ∑ j : Fin r', C (eval 0 (pderiv (Sum.inl j) (fK b))) * X j := by
      have hsum : ∑ b : Fin s, C (J0K⁻¹ a b) * ∑ j : Fin r', C (eval 0 (pderiv (Sum.inl j) (fK b))) * X j =
          ∑ j : Fin r', C (∑ b : Fin s, J0K⁻¹ a b * eval 0 (pderiv (Sum.inl j) (fK b))) * X j := by
        simp_rw [Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum, ← Finset.sum_neg_distrib]
      dsimp [vPure]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_mul, ← map_neg]; congr 1
      have hdir : ∀ b : Fin s, eval 0 (pderiv (Sum.inl j) (fK b)) = eF (eval 0 (pderiv (eqv (Sum.inl j)) (f b))) :=
        fun b => by
          rw [eval_zero, eval_zero, constantCoeff_eq, constantCoeff_eq, coeff_pderiv, coeff_pderiv,
            zero_add, zero_add]
          have h0 : (0 : (Fin r' ⊕ Fin s) →₀ ℕ) (Sum.inl j) = 0 := rfl
          have h0' : (0 : (Fin m ⊕ Fin m) →₀ ℕ) (eqv (Sum.inl j)) = 0 := rfl
          rw [h0, h0']; simp only [Nat.cast_zero, zero_add, mul_one]
          have hren := coeff_rename_mapDomain eqv.symm (eqv.symm.injective) (MvPolynomial.map eF (f b))
            (Finsupp.single (eqv (Sum.inl j)) 1)
          rw [Finsupp.mapDomain_single, Equiv.symm_apply_apply] at hren
          rw [hren, coeff_map]
      rw [hcCol_inr j a, map_neg, map_sum]
      refine congrArg (C : K →+* MvPolynomial (Fin r') K) (congrArg Neg.neg (Finset.sum_congr rfl fun b _ => ?_))
      have hinv : J0K⁻¹ a b = eF (J0F⁻¹ a b) := by
        rw [hJ0K_eq]
        have : (J0F.map eF)⁻¹ = J0F⁻¹.map eF := by
          by_cases hd : IsUnit J0F.det
          · exact Matrix.inv_eq_right_inv (by
              have h1 : (J0F.map eF) * (J0F⁻¹.map eF) = (J0F * J0F⁻¹).map eF := by
                ext r c; simp [Matrix.mul_apply, map_sum, map_mul]
              rw [h1, Matrix.mul_nonsing_inv J0F hd]
              ext r c; by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc])
          · have hd' : ¬ IsUnit (J0F.map eF).det := by
              rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
              intro hu; apply hd; rw [isUnit_iff_ne_zero] at hu ⊢
              exact fun h0 => hu (by rw [h0, map_zero])
            rw [Matrix.nonsing_inv_apply_not_isUnit _ hd', Matrix.nonsing_inv_apply_not_isUnit _ hd]
            ext r c; simp
        rw [this, Matrix.map_apply]
      change eF (J0F⁻¹ a b * eval 0 (pderiv (eqv (Sum.inl j)) (f b))) =
        J0K⁻¹ a b * eval 0 (pderiv (Sum.inl j) (fK b))
      rw [map_mul, hdir b, hinv]
    rw [hpure_eq]; dsimp [vLin]
    rw [show -∑ b, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b) -
        -∑ b, C (J0K⁻¹ a b) * ∑ j, C (eval 0 (pderiv (Sum.inl j) (fK b))) * X j =
        -∑ b, C (J0K⁻¹ a b) * (bind₁ (Sum.elim X 0) (fK b) - ∑ j, C (eval 0 (pderiv (Sum.inl j) (fK b))) * X j) by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; abel]
    refine Submodule.neg_mem _ (Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ ?_)
    intro β hβ
    by_contra hlt; push Not at hlt
    have hcoeff0 : (bind₁ (Sum.elim X 0) (fK b) - ∑ j, C (eval 0 (pderiv (Sum.inl j) (fK b))) * X j).coeff β = 0 := by
      have hdeg0 : eval 0 (fK b) = 0 := by
        dsimp [fK]; rw [eval_rename, show (0 : Fin r' ⊕ Fin s → K) ∘ eqv.symm = 0 from rfl,
          eval_zero, constantCoeff_eq, coeff_map, ← constantCoeff_eq, ← eval_zero, hf0 b, map_zero]
      by_cases h0 : β = 0
      · subst h0
        rw [coeff_sub, coeff_sum, Finset.sum_eq_zero (fun _ _ => by simp [coeff_X']), sub_zero,
          ← constantCoeff_eq, ← eval_zero]
        change aeval (0 : Fin r' → K) (bind₁ (Sum.elim X 0) (fK b)) = 0
        rw [aeval_bind₁, show (fun w => aeval (0 : Fin r' → K) (Sum.elim X 0 w)) = 0 from
          funext fun w => by cases w <;> simp]
        exact hdeg0
      · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h0
        have hj1 : 1 ≤ β j := Nat.one_le_iff_ne_zero.mpr (by simpa using hj)
        have hsing : β = Finsupp.single j 1 := by
          ext k; by_cases hkj : k = j
          · subst hkj; simp
            have hle := Finset.single_le_sum (f := fun l => β l) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj)
            change ∑ l ∈ β.support, β l < 2 at hlt; omega
          · simp only [Finsupp.single_eq_of_ne hkj]; by_contra hkn
            have hsub : ({j, k} : Finset (Fin r')) ⊆ β.support := fun l hl => by
              rcases Finset.mem_insert.mp hl with rfl | hl
              · exact Finsupp.mem_support_iff.mpr hj
              · rw [Finset.mem_singleton.mp hl]; exact Finsupp.mem_support_iff.mpr hkn
            have hs := Finset.sum_le_sum_of_subset (f := fun l => β l) hsub
            rw [Finset.sum_pair (Ne.symm hkj)] at hs
            have h1 := Finset.single_le_sum (f := fun l => β l) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj)
            have h2 := Finset.single_le_sum (f := fun l => β l) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hkn)
            change ∑ l ∈ β.support, β l < 2 at hlt; omega
        subst hsing
        rw [coeff_sub, coeff_sum]
        have h2 : ∑ j' : Fin r', (C (eval 0 (pderiv (Sum.inl j') (fK b))) * X j').coeff (Finsupp.single j 1) =
            eval 0 (pderiv (Sum.inl j) (fK b)) := by
          rw [Finset.sum_eq_single j]
          · rw [coeff_C_mul, coeff_X']; simp
          · intro j' _ hj'; rw [coeff_C_mul, coeff_X', if_neg (fun h => hj' ((Finsupp.single_left_inj one_ne_zero).mp h)), mul_zero]
          · intro h0; exact absurd (Finset.mem_univ j) h0
        rw [h2, eval_zero, constantCoeff_eq, coeff_pderiv, zero_add]
        have h0' : (0 : (Fin r' ⊕ Fin s) →₀ ℕ) (Sum.inl j) = 0 := rfl
        rw [h0', Nat.cast_zero, zero_add, mul_one, sub_eq_zero]
        rw [(fK b).as_sum, map_sum, coeff_sum]
        rw [Finset.sum_eq_single (Finsupp.single (Sum.inl j) 1)]
        · rw [monomial_eq, Finsupp.prod_single_index (by simp), pow_one, map_mul, bind₁_C_right, bind₁_X_right]
          simp [coeff_C_mul, coeff_X']
        · intro α _ hne
          rw [monomial_eq, map_mul, bind₁_C_right, coeff_C_mul]
          suffices (bind₁ (Sum.elim X (0 : Fin s → MvPolynomial (Fin r') K)) (α.prod fun t e => X t ^ e)).coeff (Finsupp.single j 1) = 0 by
            rw [this, mul_zero]
          rw [Finsupp.prod, map_prod]
          by_cases hαr : ∃ a : Fin s, Sum.inr a ∈ α.support
          · obtain ⟨a, ha⟩ := hαr
            rw [Finset.prod_eq_zero ha (by
              simp [map_pow, zero_pow (Finsupp.mem_support_iff.mp ha)])]
            simp
          · push Not at hαr
            have heq_p : ∏ t ∈ α.support, bind₁ (Sum.elim X (0 : Fin s → MvPolynomial (Fin r') K)) (X t ^ α t) =
                monomial (Finsupp.comapDomain Sum.inl α Sum.inl_injective.injOn) 1 := by
              rw [monomial_eq, map_one, one_mul, Finsupp.prod]
              have hsupp : (Finsupp.comapDomain Sum.inl α Sum.inl_injective.injOn).support =
                  α.support.preimage Sum.inl Sum.inl_injective.injOn := by
                ext k; simp [Finsupp.mem_support_iff]
              rw [hsupp]
              refine Finset.prod_bij (fun t ht => match t with
                | Sum.inl i => i
                | Sum.inr a => absurd ht (hαr a)) ?_ ?_ ?_ ?_
              · intro t ht; cases t with
                | inl i => exact Finset.mem_preimage.mpr ht
                | inr a => exact absurd ht (hαr a)
              · intro t₁ ht₁ t₂ ht₂ heq
                cases t₁ with
                | inl i₁ => cases t₂ with
                  | inl i₂ => exact congrArg Sum.inl heq
                  | inr a₂ => exact absurd ht₂ (hαr a₂)
                | inr a₁ => exact absurd ht₁ (hαr a₁)
              · intro i hi; exact ⟨Sum.inl i, Finset.mem_preimage.mp hi, rfl⟩
              · intro t ht; cases t with
                | inl i => simp [map_pow, Finsupp.comapDomain_apply]
                | inr a => exact absurd ht (hαr a)
            rw [heq_p, coeff_monomial]
            refine if_neg fun heq => hne ?_
            ext t; cases t with
            | inl i =>
              have := congrArg (fun g : Fin r' →₀ ℕ => g i) heq
              simpa [Finsupp.single_apply] using this
            | inr a =>
              have h1 : α (Sum.inr a) = 0 := Finsupp.notMem_support_iff.mp (hαr a)
              simp [h1]
        · intro h0; rw [notMem_support_iff.mp h0, map_zero, map_zero]; simp
    exact (mem_support_iff.mp hβ) hcoeff0
  -- Bound coefficients of vLin a - vPure a
  choose fnD hfnD using fun t : Fin s × (Fin r' →₀ ℕ) =>
    V4LRU.LocalHaarCoords.hex_nat_val ((vLin t.1 - vPure t.1).coeff t.2)
  let Ssup := (Finset.univ : Finset (Fin s)).biUnion fun a => (vLin a - vPure a).support.image fun β => (a, β)
  let CD : ℕ := Ssup.sup fnD
  have hCD : ∀ a β, β ∈ (vLin a - vPure a).support →
      Valued.v ((vLin a - vPure a).coeff β) ≤ WithZero.exp (CD : ℤ) := fun a β hβ =>
    (hfnD (a, β)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := fnD)
        (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem _ hβ⟩)))
  -- Combine with hlin: ∀ z, Valued.v (wOf x z - ∑ j, uOf x j * eF (cCol j z)) ≤ exp (-(2*M - C_lin2))
  let C_lin2 : ℕ := max C_lin CD
  have hw_lin : ∀ x : H, ∀ M : ℕ, M_lin ≤ M →
      (∀ z, Valued.v (wOf x z) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ z, Valued.v (wOf x z - ∑ j : Fin r', uOf x j * eF (cCol j z)) ≤
        WithZero.exp (-((M : ℤ) * 2 - C_lin2)) := fun x M hM hx z => by
    have hu : ∀ i, Valued.v (uOf x i) ≤ WithZero.exp (-(M : ℤ)) := fun i => hx (eqv (Sum.inl i))
    rcases eqv.surjective z with ⟨t, rfl⟩
    cases t with
    | inl i =>
      have heq : ∑ j : Fin r', uOf x j * eF (cCol j (eqv (Sum.inl i))) = uOf x i := by
        rw [Finset.sum_eq_single i]
        · rw [hcCol_inl i i, if_pos rfl, map_one, mul_one]
        · intro j _ hj; rw [hcCol_inl j i, if_neg hj.symm, map_zero, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ i) h0
      rw [heq]; change Valued.v (uOf x i - uOf x i) ≤ _; simp
    | inr a =>
      have h1 := hlin x M hM hx a
      have h2 : Valued.v (eval (uOf x) (vLin a) - eval (uOf x) (vPure a)) ≤
          WithZero.exp (-((M : ℤ) * 2 - CD)) := by
        rw [← map_sub, eval_eq']
        refine V4LRU.LocalHaarCoords.val_sum_le Valued.v _ _ _ fun β hβ => ?_
        rw [map_mul, map_prod]
        have hdeg : 2 ≤ β.sum (fun _ e => e) := hdiff_v_mem a β hβ
        have hmon : ∏ i : Fin r', Valued.v (uOf x i) ^ β i ≤ WithZero.exp (-((M : ℤ) * 2)) := by
          have hp : ∏ i : Fin r', Valued.v (uOf x i) ^ β i ≤
              ∏ i : Fin r', WithZero.exp (-((M : ℤ) * (β i : ℤ))) :=
            Finset.prod_le_prod' fun i _ =>
              (pow_le_pow_left' (hu i) (β i)).trans_eq (by rw [← WithZero.exp_nsmul]; congr 1; ring)
          refine hp.trans ?_
          have heq : ∀ (T : Finset (Fin r')),
              ∏ i ∈ T, WithZero.exp (-((M : ℤ) * (β i : ℤ))) =
              WithZero.exp (-((M : ℤ) * (∑ i ∈ T, β i : ℕ))) := fun T => by
            induction T using Finset.induction_on with
            | empty => simp
            | insert i T hi ih =>
              rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← WithZero.exp_add]
              congr 1; push_cast; ring
          rw [heq Finset.univ]; refine WithZero.exp_le_exp.mpr ?_
          have hd' : (2 : ℤ) ≤ ((∑ i : Fin r', β i : ℕ) : ℤ) := by
            have hs1 : ∑ i ∈ β.support, β i = ∑ i : Fin r', β i :=
              Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
            have hs2 : 2 ≤ ∑ i ∈ β.support, β i := hdeg
            exact_mod_cast hs1 ▸ hs2
          nlinarith
        simp_rw [map_pow]
        exact (mul_le_mul' (hCD a β hβ) hmon).trans_eq (by rw [← WithZero.exp_add]; congr 1; ring)
      have hpure_ev : eval (uOf x) (vPure a) = ∑ j : Fin r', uOf x j * eF (cCol j (eqv (Sum.inr a))) := by
        simp [vPure, map_sum, map_mul, mul_comm]
      rw [← hpure_ev]
      change Valued.v (wOf x (eqv (Sum.inr a)) - eval (uOf x) (vPure a)) ≤ _
      rw [show wOf x (eqv (Sum.inr a)) - eval (uOf x) (vPure a) =
          (wOf x (eqv (Sum.inr a)) - eval (uOf x) (vLin a)) + (eval (uOf x) (vLin a) - eval (uOf x) (vPure a)) by ring]
      exact (Valued.v.map_add _ _).trans (max_le
        (h1.trans (WithZero.exp_le_exp.mpr (by dsimp [C_lin2]; omega)))
        (h2.trans (WithZero.exp_le_exp.mpr (by dsimp [C_lin2]; omega))))
  -- Bound d1, d2 of conj g x from entry bounds on (valH x).val - 1 and (valH x).inv - 1
  let C_proj : ℕ := CP + CcE + 2 * CgE
  let C_g : ℕ := 2 * C_proj + 2 * CeE + CcC + C_lin2 + C_inv
  have hCp_eq : (C_proj : ℤ) = CP + CcE + 2 * CgE := by push_cast [C_proj]; rfl
  have hCg_eq : (C_g : ℤ) = 2 * (C_proj : ℤ) + 2 * CeE + CcC + C_lin2 + C_inv := by push_cast [C_g]; rfl
  refine ⟨C_g, fun x M hM hx => ?_⟩
  have hmat_bd : ∀ (X : Matrix (Fin n) (Fin n) Ev) (D : ℤ),
      (∀ a b, Valued.v (X a b) ≤ γ ^ (-D)) →
      ∀ a b, Valued.v (((valH g).val * X * (valH g).inv) a b) ≤ γ ^ (-(D + 2 * CgE)) := fun X D hX a b => by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine V4LRU.LocalHaarCoords.val_sum_le Valued.v _ _ _ fun d _ =>
      V4LRU.LocalHaarCoords.val_sum_le Valued.v _ _ _ fun c _ => ?_
    rw [map_mul, map_mul]
    calc Valued.v ((valH g).val a c) * Valued.v (X c d) * Valued.v ((valH g).inv d b)
        ≤ γ ^ (-(CgE : ℤ)) * γ ^ (-D) * γ ^ (-(CgE : ℤ)) :=
          mul_le_mul' (mul_le_mul' (hCg1 a c) (hX c d)) (hCg2 d b)
      _ = γ ^ (-(D + 2 * CgE)) := by
          rw [← zpow_add₀ hγ_pos.ne', ← zpow_add₀ hγ_pos.ne']; congr 1; ring
  have hcoord_bd : ∀ (X : Matrix (Fin n) (Fin n) Ev) (cX : Fin dFull → K) (D : ℤ),
      (∀ l, ι (cX l) = ∑ a, ∑ b, coeffEv l a b * X a b) →
      (∀ a b, Valued.v (X a b) ≤ γ ^ (-D)) →
      ∀ k : Fin m, Valued.v (∑ l, eF (P_mat k l) * cX l) ≤ WithZero.exp (D + (CP + CcE)) :=
    fun X cX D hcX hX k => by
      refine V4LRU.LocalHaarCoords.val_sum_le Valued.v _ _ _ fun l _ => ?_
      have hcl : Valued.v (cX l) ≤ WithZero.exp (D + CcE) := by
        rw [← hval_iff, hcX l]
        have heq_γ : γ ^ (-(D + CcE)) = γ ^ (-(CcE : ℤ)) * γ ^ (-D) := by
          rw [← zpow_add₀ hγ_pos.ne']; congr 1; ring
        rw [heq_γ]
        exact V4LRU.LocalHaarCoords.val_sum_le Valued.v _ _ _ fun a _ =>
          V4LRU.LocalHaarCoords.val_sum_le Valued.v _ _ _ fun b _ => by
            rw [map_mul]; exact mul_le_mul' (hCc l a b) (hX a b)
      rw [map_mul]
      exact (mul_le_mul' (hCP k l) hcl).trans_eq (by rw [← WithZero.exp_add]; congr 1; ring)
  have hconj_v : ∀ (X : Matrix (Fin n) (Fin n) Ev) (D : ℤ),
      (∀ a b, Valued.v (X a b) ≤ γ ^ (-D)) →
      ∀ a b, Valued.v (((valH g).val * X * (valH g).inv) a b) ≤ γ ^ (-(D + 2 * CgE)) := hmat_bd
  have hcg_val : (valH (MulAut.conj g x)).val - 1 = (valH g).val * ((valH x).val - 1) * (valH g).inv := by
    change (valH (g * x * g⁻¹)).val - 1 = _
    rw [hvalH_mul, hvalH_mul, hvalH_inv]
    change (valH g).val * (valH x).val * (valH g).inv - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (valH g).val_inv]
  have hcg_inv : (valH (MulAut.conj g x)).inv - 1 = (valH g).val * ((valH x).inv - 1) * (valH g).inv := by
    change (valH (g * x * g⁻¹)).inv - 1 = _
    rw [hvalH_mul, hvalH_mul, hvalH_inv]
    have hinv_eq : ((valH g) * (valH x) * (valH g)⁻¹).inv = (valH g).val * (valH x).inv * (valH g).inv :=
      congrArg Units.val (show ((valH g) * (valH x) * (valH g)⁻¹)⁻¹ = (valH g) * (valH x)⁻¹ * (valH g)⁻¹ by group)
    rw [hinv_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (valH g).val_inv]
  have hsum_bd : ∀ (d : Fin m → K) (D : ℤ), (∀ k, Valued.v (d k) ≤ WithZero.exp D) →
      ∀ a b, Valued.v ((∑ k, ι (d k) • (e k).map inc) a b) ≤ γ ^ (-(D + CeE)) := fun d D hd a b => by
    rw [Matrix.sum_apply]
    have heq_γ : γ ^ (-(D + CeE)) = γ ^ (-D) * γ ^ (-(CeE : ℤ)) := by
      rw [← zpow_add₀ hγ_pos.ne']; congr 1; ring
    rw [heq_γ]
    refine V4LRU.LocalHaarCoords.val_sum_le Valued.v _ _ _ fun k _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_mul]
    exact mul_le_mul' ((hval_iff (d k) D).mpr (hd k)) (hCe k a b)
  constructor
  · -- Part 1: ∀ z, v (wOf (conj g x) z) ≤ exp (-(M - C_g))
    intro z
    cases z with
    | inl k =>
      change Valued.v (d1Of (MulAut.conj g x) k) ≤ WithZero.exp (-((M : ℤ) - (C_g : ℤ)))
      have hX := hsum_bd (d1Of x) (-(M : ℤ)) (fun j => hx (Sum.inl j))
      have hY := hconj_v _ (-(M : ℤ) + CeE) hX
      rw [← hd1_eq x, ← hcg_val] at hY
      have hb := hcoord_bd _ _ (-(M : ℤ) + CeE + 2 * CgE) (hc1_def _) hY k
      rw [hd1_def]
      exact hb.trans (show WithZero.exp (-(M : ℤ) + CeE + 2 * CgE + (CP + CcE)) ≤ WithZero.exp (-((M : ℤ) - (C_g : ℤ))) from
        WithZero.exp_le_exp.mpr (by linarith))
    | inr k =>
      change Valued.v (d2Of (MulAut.conj g x) k) ≤ WithZero.exp (-((M : ℤ) - (C_g : ℤ)))
      have hX := hsum_bd (d2Of x) (-(M : ℤ)) (fun j => hx (Sum.inr j))
      have hY := hconj_v _ (-(M : ℤ) + CeE) hX
      rw [← hd2_eq x, ← hcg_inv] at hY
      have hb := hcoord_bd _ _ (-(M : ℤ) + CeE + 2 * CgE) (hc2_def _) hY k
      rw [hd2_def]
      exact hb.trans (show WithZero.exp (-(M : ℤ) + CeE + 2 * CgE + (CP + CcE)) ≤ WithZero.exp (-((M : ℤ) - (C_g : ℤ))) from
        WithZero.exp_le_exp.mpr (by linarith))
  · -- Part 2: ∀ i, v (uOf (conj g x) i - MgK.mulVec (uOf x) i) ≤ exp (-(2*M - C_g))
    let err : Fin m → K := fun k => d1Of x k - ∑ j : Fin r', uOf x j * eF (cCol j (Sum.inl k))
    have herr_bd : ∀ k, Valued.v (err k) ≤ WithZero.exp (-((M : ℤ) * 2 - C_lin2)) :=
      fun k => hw_lin x M hM hx (Sum.inl k)
    let Emat : Matrix (Fin n) (Fin n) Ev := (valH g).val * (∑ k, ι (err k) • (e k).map inc) * (valH g).inv
    have hconj_decomp : (valH (MulAut.conj g x)).val - 1 =
        (∑ k, ι (∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (Sum.inl k))) • (e k).map inc) + Emat := by
      rw [hcg_val, hd1_eq x]
      have hsplit : ∑ k, ι (d1Of x k) • (e k).map inc =
          (∑ j, ι (uOf x j) • (∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k).map inc) +
          (∑ k, ι (err k) • (e k).map inc) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.map_apply, map_sum, map_mul, Finset.mul_sum, err, map_sub, sub_mul,
          Finset.sum_sub_distrib]
        have hswap : ∑ j : Fin r', ∑ k : Fin m, ι (uOf x j) * (inc (algebraMap F B (cCol j (Sum.inl k))) * inc (e k a b)) =
            ∑ k : Fin m, (∑ j : Fin r', ι (uOf x j) * ι (eF (cCol j (Sum.inl k)))) * inc (e k a b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by rw [← hι_eF]; ring
        rw [hswap]; ring
      rw [hsplit, Matrix.mul_add, Matrix.add_mul]
      congr 1
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      calc ∑ j : Fin r', ι (uOf x j) • ((valH g).val * (∑ k, algebraMap F B (cCol j (Sum.inl k)) • e k).map inc * (valH g).inv)
          = ∑ j : Fin r', ι (uOf x j) • ∑ i', ι (MgK i' j) • (∑ k, algebraMap F B (cCol i' (Sum.inl k)) • e k).map inc :=
            Finset.sum_congr rfl fun j _ => by rw [hMg_eq j]
        _ = ∑ k, ι (∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (Sum.inl k))) • (e k).map inc := by
            ext a b
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
              Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
            simp_rw [← hι_eF]
            trans ∑ j, ∑ i', ∑ k, ι (uOf x j) * (ι (MgK i' j) * (ι (eF (cCol i' (Sum.inl k))) * inc (e k a b)))
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ =>
                Finset.sum_congr rfl fun k _ => by rfl
            · trans ∑ j, ∑ k, ∑ i', ι (uOf x j) * (ι (MgK i' j) * (ι (eF (cCol i' (Sum.inl k))) * inc (e k a b)))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => by ring
    -- Apply P_mat * coeffEv to hconj_decomp to bound d1Of (conj g x) k - ∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (inl k))
    have hd1_approx : ∀ k : Fin m,
        Valued.v (d1Of (MulAut.conj g x) k - ∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (Sum.inl k))) ≤
        WithZero.exp (-((M : ℤ) * 2 - (C_lin2 + CeE + 2 * CgE + CP + CcE))) := fun k => by
      have hE_bd := hconj_v _ (-((M : ℤ) * 2 - C_lin2) + CeE) (hsum_bd err _ herr_bd)
      let tK : Fin m → K := fun j => ∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (Sum.inl j))
      let cE : Fin dFull → K := fun l => c1Of (MulAut.conj g x) l - ∑ j, eF (A_mat j l) * tK j
      have hcE_eq : ∀ l, ι (cE l) = ∑ a, ∑ b, coeffEv l a b * Emat a b := fun l => by
        dsimp [cE]; rw [map_sub, hc1_def]
        change (∑ a, ∑ b, coeffEv l a b * ((valH (MulAut.conj g x)).val - 1) a b) - _ = _
        rw [hconj_decomp]
        simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        change (∑ a, ∑ b, coeffEv l a b * (∑ j, ι (tK j) • (e j).map inc) a b +
            ∑ a, ∑ b, coeffEv l a b * Emat a b) - ι (∑ j, eF (A_mat j l) * tK j) = _
        suffices h : ∑ a, ∑ b, coeffEv l a b * (∑ j, ι (tK j) • (e j).map inc) a b =
            ι (∑ j, eF (A_mat j l) * tK j) by rw [h, add_sub_cancel_left]
        have he_sub : ∑ j, ι (tK j) • (e j).map inc = ∑ l', ι (∑ j, eF (A_mat j l') * tK j) • (eFull l').map inc := by
          ext a b
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
            map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, he_to_full, hι_eF]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [he_sub]
        calc ∑ a, ∑ b, coeffEv l a b * (∑ l', ι (∑ j, eF (A_mat j l') * tK j) • (eFull l').map inc) a b
            = ∑ l', ι (∑ j, eF (A_mat j l') * tK j) *
                ∑ a, ∑ b, coeffEv l a b * ((eFull l').map inc) a b := by
              simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              trans ∑ a, ∑ l', ∑ b, coeffEv l a b * (ι (∑ j, eF (A_mat j l') * tK j) * ((eFull l').map inc) a b)
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
          _ = ι (∑ j, eF (A_mat j l) * tK j) := by simp_rw [hdual_Ev l]; simp
      have hd_sub : d1Of (MulAut.conj g x) k - tK k = ∑ l, eF (P_mat k l) * cE l := by
        dsimp [cE]; rw [hd1_def]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
        simp_rw [Finset.mul_sum]
        calc tK k = ∑ j, eF (∑ l, P_mat k l * A_mat j l) * tK j := by
              simp_rw [hPA k]
              rw [Finset.sum_eq_single k]; · simp
              · intro j _ hj; rw [if_neg hj.symm, map_zero, zero_mul]
              · intro h0; exact absurd (Finset.mem_univ k) h0
          _ = ∑ j, ∑ l, eF (P_mat k l) * (eF (A_mat j l) * tK j) :=
              Finset.sum_congr rfl fun j _ => by
                rw [map_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
          _ = ∑ l, ∑ j, eF (P_mat k l) * (eF (A_mat j l) * tK j) := Finset.sum_comm
      rw [hd_sub]
      exact (hcoord_bd Emat cE _ hcE_eq hE_bd k).trans (WithZero.exp_le_exp.mpr (by omega))
    intro i
    cases he : eqv (Sum.inl i) with
    | inl k =>
      dsimp only [uOf, wOf]; rw [he]
      change Valued.v (d1Of (MulAut.conj g x) k - MgK.mulVec (uOf x) i) ≤ _
      have htarget : ∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (Sum.inl k)) = MgK.mulVec (uOf x) i := by
        rw [Finset.sum_eq_single i]
        · have := hcCol_inl i i; rw [he] at this; rw [this, if_pos rfl, map_one, mul_one]
        · intro i' _ hi'; have := hcCol_inl i' i; rw [he] at this; rw [this, if_neg hi'.symm, map_zero, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ i) h0
      rw [← htarget]
      exact (hd1_approx k).trans (WithZero.exp_le_exp.mpr (by dsimp [C_g, C_proj]; omega))
    | inr k =>
      dsimp only [uOf, wOf]; rw [he]
      change Valued.v (d2Of (MulAut.conj g x) k - MgK.mulVec (uOf x) i) ≤ _
      have htarget : -∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (Sum.inl k)) = MgK.mulVec (uOf x) i := by
        rw [← Finset.sum_neg_distrib, Finset.sum_eq_single i]
        · have := hcCol_inl i i; rw [he] at this; rw [hcCol_neg i k] at this
          rw [← mul_neg, ← map_neg, this, if_pos rfl, map_one, mul_one]
        · intro i' _ hi'; have := hcCol_inl i' i; rw [he] at this; rw [hcCol_neg i' k] at this
          rw [← mul_neg, ← map_neg, this, if_neg hi'.symm, map_zero, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ i) h0
      have hw_cg : ∀ z, Valued.v (wOf (MulAut.conj g x) z) ≤ WithZero.exp (-((M : ℤ) - (C_proj + CeE))) := by
        intro z; cases z with
        | inl k' =>
          have hX := hsum_bd (d1Of x) (-(M : ℤ)) (fun j => hx (Sum.inl j))
          have hY := hconj_v _ (-(M : ℤ) + CeE) hX; rw [← hd1_eq x, ← hcg_val] at hY
          have hb := hcoord_bd _ _ (-(M : ℤ) + CeE + 2 * CgE) (hc1_def _) hY k'
          change Valued.v (d1Of (MulAut.conj g x) k') ≤ _; rw [hd1_def]
          exact hb.trans (show WithZero.exp (-(M : ℤ) + CeE + 2 * CgE + (CP + CcE)) ≤ WithZero.exp (-((M : ℤ) - (C_proj + CeE))) from
            WithZero.exp_le_exp.mpr (by linarith))
        | inr k' =>
          have hX := hsum_bd (d2Of x) (-(M : ℤ)) (fun j => hx (Sum.inr j))
          have hY := hconj_v _ (-(M : ℤ) + CeE) hX; rw [← hd2_eq x, ← hcg_inv] at hY
          have hb := hcoord_bd _ _ (-(M : ℤ) + CeE + 2 * CgE) (hc2_def _) hY k'
          change Valued.v (d2Of (MulAut.conj g x) k') ≤ _; rw [hd2_def]
          exact hb.trans (show WithZero.exp (-(M : ℤ) + CeE + 2 * CgE + (CP + CcE)) ≤ WithZero.exp (-((M : ℤ) - (C_proj + CeE))) from
            WithZero.exp_le_exp.mpr (by linarith))
      have hinv_cg : Valued.v (d2Of (MulAut.conj g x) k + d1Of (MulAut.conj g x) k) ≤
          WithZero.exp (2 * (-((M : ℤ) - (C_proj + CeE))) + C_inv) :=
        hinv_bd (MulAut.conj g x) (-((M : ℤ) - (C_proj + CeE))) hw_cg k
      rw [← htarget, show d2Of (MulAut.conj g x) k - -∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (Sum.inl k)) =
          (d2Of (MulAut.conj g x) k + d1Of (MulAut.conj g x) k) -
          (d1Of (MulAut.conj g x) k - ∑ i', MgK.mulVec (uOf x) i' * eF (cCol i' (Sum.inl k))) by ring]
      exact (Valued.v.map_sub _ _).trans (max_le
        (hinv_cg.trans (WithZero.exp_le_exp.mpr (by linarith)))
        ((hd1_approx k).trans (WithZero.exp_le_exp.mpr (by linarith))))

end
end V4LRU.LocalHaarConj