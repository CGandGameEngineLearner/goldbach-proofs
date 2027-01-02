import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.AdDet
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalVanish
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv5

/-!
Lie algebra basis `v : Fin r' → M_n(B)` of `lieG G` from the pivot decomposition
`eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m)` of `JF`, dual functionals `ℓ : Fin r' → M_n(B) →ₗ[B] B`,
adjoint equivariance `g * v_j * g⁻¹ = ∑ i, M_g i j • v_i` for all `g` satisfying `S`, and
`det M_g = 1` via `LocalVanish.ad_det_eq_one_local`.
-/

namespace V4LRU.LocalLie
noncomputable section

open MvPolynomial
open scoped BigOperators Classical

/-- Helper: valuation of a finite sum bounded by `B`. -/
lemma val_sum_le {R Γ α : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (S : Finset α) (f : α → R) (B : Γ)
    (hf : ∀ x ∈ S, v (f x) ≤ B) : v (∑ x ∈ S, f x) ≤ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact (v.map_add _ _).trans (max_le (hf x (Finset.mem_insert_self x S))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))

/-- Helper: directional derivative at `0` (i.e. `coeff 1` along `t ↦ t * c`). -/
def dirDeriv0 {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (c : σ → R) (q : MvPolynomial σ R) : R :=
  ∑ j : σ, eval 0 (pderiv j q) * c j

lemma dirDeriv0_eq_coeff1 {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (c : σ → R) (q : MvPolynomial σ R) :
    (eval₂ Polynomial.C (fun j => Polynomial.X * Polynomial.C (c j)) q).coeff 1 = dirDeriv0 c q := by
  have h := V4LRU.AdDet.coeff1_eq_sum_pderiv (0 : σ → R) c q
  simpa [dirDeriv0] using h

lemma dirDeriv0_add {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (c : σ → R) (p q : MvPolynomial σ R) :
    dirDeriv0 c (p + q) = dirDeriv0 c p + dirDeriv0 c q := by
  simp only [dirDeriv0, map_add, add_mul, Finset.sum_add_distrib]

lemma dirDeriv0_sum {σ α : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (c : σ → R) (T : Finset α) (f : α → MvPolynomial σ R) :
    dirDeriv0 c (∑ x ∈ T, f x) = ∑ x ∈ T, dirDeriv0 c (f x) := by
  induction T using Finset.induction_on with
  | empty => simp [dirDeriv0]
  | insert a T ha ih => rw [Finset.sum_insert ha, dirDeriv0_add, ih, Finset.sum_insert ha]

lemma dirDeriv0_mul {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (c : σ → R) (p q : MvPolynomial σ R) :
    dirDeriv0 c (p * q) = eval 0 p * dirDeriv0 c q + dirDeriv0 c p * eval 0 q := by
  simp only [dirDeriv0, pderiv_mul, map_add, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma dirDeriv0_X {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (c : σ → R) (j : σ) :
    dirDeriv0 c (X j) = c j := by
  simp only [dirDeriv0, pderiv_X, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma dirDeriv0_C {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (c : σ → R) (a : R) :
    dirDeriv0 c (C a) = 0 := by
  simp [dirDeriv0]

lemma dirDeriv0_map {σ : Type*} [Fintype σ] {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c : σ → R) (q : MvPolynomial σ R) :
    dirDeriv0 (φ ∘ c) (MvPolynomial.map φ q) = φ (dirDeriv0 c q) := by
  simp only [dirDeriv0, map_sum, map_mul, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_map, eval_map, eval₂_eq', eval_eq', map_sum]
  congr 1; refine Finset.sum_congr rfl fun α _ => ?_
  simp [map_mul, map_prod, map_pow]

private lemma eval₂_eval₂ {σ τ R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (k : S →+* T) (h : τ → T) (f : R →+* S) (g : σ → MvPolynomial τ S) (p : MvPolynomial σ R) :
    eval₂ k h (eval₂ (C.comp f) g p) = eval₂ (k.comp f) (fun x => eval₂ k h (g x)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p x ihp => simp [ihp]

lemma dirDeriv0_rename {σ τ : Type*} [Fintype σ] [Fintype τ] {R : Type*} [CommRing R]
    (e : σ ≃ τ) (c : τ → R) (q : MvPolynomial σ R) :
    dirDeriv0 c (rename e q) = dirDeriv0 (c ∘ e) q := by
  rw [← dirDeriv0_eq_coeff1, ← dirDeriv0_eq_coeff1]
  refine congrArg (fun p : Polynomial R => p.coeff 1) ?_
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, eval₂_add, ihp, ihq]
  | mul_X p x ihp => simp only [map_mul, eval₂_mul, rename_X, eval₂_X, Function.comp_apply, ihp]

private lemma dirDeriv0_mem_sq_X {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (c : σ → R) {r : MvPolynomial σ R}
    (hr : r ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ R))) ^ 2) :
    dirDeriv0 c r = 0 := by
  let J : Ideal (MvPolynomial σ R) := Ideal.span (Set.range X)
  have hlin0 : ∀ a ∈ J, eval 0 a = 0 := fun a ha => Submodule.span_induction
    (by rintro _ ⟨t, rfl⟩; simp) (map_zero _)
    (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun x _ _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha
  have hr' : r ∈ J * J := by rwa [← pow_two]
  exact Submodule.mul_induction_on hr'
    (fun a ha b hb => by rw [dirDeriv0_mul, hlin0 a ha, hlin0 b hb, zero_mul, mul_zero, add_zero])
    (fun _ _ hx hy => by rw [dirDeriv0_add, hx, hy, add_zero])

private lemma hchain_eq {n m : ℕ} {B : Type*} [Field B]
    (e : Fin m → Matrix (Fin n) (Fin n) B) (c : Fin m ⊕ Fin m → B)
    (hc_neg : ∀ k, c (Sum.inr k) = -c (Sum.inl k))
    (q : MvPolynomial (Bool × Fin n × Fin n) B) :
    let v : Matrix (Fin n) (Fin n) B := ∑ k, c (Sum.inl k) • e k
    let φB : Bool × Fin n × Fin n → MvPolynomial (Fin m ⊕ Fin m) B := fun z =>
      if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
          ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
      else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
          ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)
    (eval₂ Polynomial.C (fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
        Polynomial.X * Polynomial.C (ICCDL.cdMat v (-v) z)) q).coeff 1 =
    dirDeriv0 c (eval₂Hom C φB q) := by
  intro v φB
  rw [← dirDeriv0_eq_coeff1]
  refine congrArg (fun p : Polynomial B => p.coeff 1) ?_
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, eval₂_add, ihp, ihq]
  | mul_X p z ihp =>
    simp only [map_mul, eval₂_mul, eval₂_X, eval₂Hom_X', ihp]
    congr 1
    rcases z with ⟨bl, a, b⟩
    cases bl
    · dsimp only [φB, ICCDL.cdMat]; simp only [Bool.false_eq_true, ite_false]
      rw [eval₂_add, eval₂_C, eval₂_sum]
      congr 1
      have hneg : (-v) a b = ∑ k : Fin m, -(c (Sum.inl k) * e k a b) := by
        dsimp only [v]; rw [Matrix.neg_apply, Matrix.sum_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp
      rw [hneg, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval₂_mul, eval₂_C, eval₂_X, hc_neg k, map_neg, map_neg, map_mul]; ring
    · dsimp only [φB, ICCDL.cdMat]; simp only [ite_true]
      rw [eval₂_add, eval₂_C, eval₂_sum]
      congr 1
      have hv_ab : v a b = ∑ k : Fin m, c (Sum.inl k) * e k a b := by
        dsimp only [v]; rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun k _ => by simp
      rw [hv_ab, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval₂_mul, eval₂_C, eval₂_X, map_mul]; ring

private lemma coeff1_comp_psi {n m : ℕ} {B : Type*} [Field B]
    (A : Matrix (Fin n) (Fin n) B)
    (dB : Fin m ⊕ Fin m → B)
    (ΨB : Fin m ⊕ Fin m → MvPolynomial (Bool × Fin n × Fin n) B)
    (hΨ_ev1 : ∀ x, eval (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1) (ΨB x) = 0)
    (hψ_val : ∀ x, (eval₂ Polynomial.C (fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
      Polynomial.X * Polynomial.C (ICCDL.cdMat A (-A) z)) (ΨB x)).coeff 1 = dB x)
    (q : MvPolynomial (Fin m ⊕ Fin m) B) :
    let evT : MvPolynomial (Bool × Fin n × Fin n) B →+* Polynomial B :=
      eval₂Hom Polynomial.C (fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
        Polynomial.X * Polynomial.C (ICCDL.cdMat A (-A) z))
    (evT (eval₂ C ΨB q)).coeff 0 = eval 0 q ∧
    (evT (eval₂ C ΨB q)).coeff 1 = dirDeriv0 dB q := by
  intro evT
  have hc0_ψ : ∀ x, (evT (ΨB x)).coeff 0 = 0 := fun x => by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hcomp : (Polynomial.evalRingHom 0).comp evT = eval (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evT]
      · intro z; simp [evT]
    have := congrArg (fun φ => φ (ΨB x)) hcomp
    simpa using this.trans (hΨ_ev1 x)
  have hcm : ∀ (P Q : Polynomial B), (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 :=
    fun P Q => by simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  induction q using MvPolynomial.induction_on with
  | C a => simp [evT, dirDeriv0_C]
  | add p q ihp ihq =>
    rw [eval₂_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, dirDeriv0_add,
      ihp.1, ihp.2, ihq.1, ihq.2]
    exact ⟨rfl, rfl⟩
  | mul_X p x ihp =>
    rw [eval₂_mul, eval₂_X, map_mul]
    exact ⟨by rw [Polynomial.mul_coeff_zero, ihp.1, hc0_ψ x, mul_zero, map_mul, eval_X, Pi.zero_apply, mul_zero],
           by rw [hcm, ihp.1, ihp.2, hc0_ψ x, show (evT (ΨB x)).coeff 1 = dB x from hψ_val x, mul_zero, add_zero, dirDeriv0_mul, dirDeriv0_X,
                eval_X, Pi.zero_apply, mul_zero, add_zero]⟩

private lemma matrix_eq_sum_single {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    M = ∑ a : Fin n, ∑ b : Fin n, M a b • Matrix.single a b (1 : R) := by
  ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · rw [Matrix.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'; rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j' _ => by simp [hi']
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma lieG_mem_span_e {p n m : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [CharP (AlgebraicClosure F) p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (ICCDL.cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    (L : IntermediateField F (AlgebraicClosure F))
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F)))
    {A : Matrix (Fin n) (Fin n) (AlgebraicClosure F)} (hA : A ∈ V4LRU.AdDet.lieG G) :
    A ∈ Submodule.span (AlgebraicClosure F) (Set.range e) := by
  let B := AlgebraicClosure F
  let Z := Bool × Fin n × Fin n
  by_contra hnot
  obtain ⟨W1, hc1⟩ := Submodule.exists_isCompl (Submodule.span B (Set.range e))
  let p1 := Submodule.projectionOnto W1 (Submodule.span B (Set.range e)) hc1.symm
  have hpA : p1 A ≠ 0 := by
    obtain ⟨w0, hw0, u0, hu0, hwu⟩ := Submodule.mem_sup.mp
      (by rw [hc1.symm.sup_eq_top]; trivial : A ∈ W1 ⊔ Submodule.span B (Set.range e))
    have hw_ne : w0 ≠ 0 := fun h0 => hnot (by rw [← hwu, h0, zero_add]; exact hu0)
    have hpeq : (p1 A).val = w0 := by
      rw [← hwu, map_add]
      have h1 : p1 w0 = ⟨w0, hw0⟩ := Submodule.projectionOnto_apply_left hc1.symm ⟨w0, hw0⟩
      have h2 : p1 u0 = 0 := Submodule.projectionOnto_apply_right hc1.symm ⟨u0, hu0⟩
      rw [h1, h2, add_zero]
    exact fun h0 => hw_ne (hpeq.symm.trans (congrArg Subtype.val h0))
  let bW := Module.Basis.ofVectorSpace B ↥W1
  have hne_rep : bW.repr (p1 A) ≠ 0 := fun h0 => hpA (bW.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨iw, hiw⟩ := Finsupp.ne_iff.mp hne_rep
  let φ : ↥W1 →ₗ[B] B := (Finsupp.lapply iw).comp bW.repr.toLinearMap
  let ℓM : Matrix (Fin n) (Fin n) B →ₗ[B] B := φ.comp p1
  have hℓ_e : ∀ k, ℓM (e k) = 0 := fun k => by
    change φ (p1 (e k)) = 0
    have : p1 (e k) = 0 := Submodule.projectionOnto_apply_right hc1.symm ⟨e k, Submodule.subset_span ⟨k, rfl⟩⟩
    rw [this, map_zero]
  have hℓ_A : ℓM A ≠ 0 := hiw
  let qL : MvPolynomial Z B := ∑ a : Fin n, ∑ b : Fin n, C (ℓM (Matrix.single a b 1)) * X (true, a, b)
  have hsub_span : Submodule.span B (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) B)) ≤
      Submodule.span B (Set.range e) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    have hbl_eq : (b l).map (ZMod.castHom (dvd_refl p) B) = ∑ k, (Cmat.inv l k).val • e k := by
      calc (b l).map (ZMod.castHom (dvd_refl p) B)
          = ∑ j, (1 : Matrix (Fin m) (Fin m) B) l j • (b j).map (ZMod.castHom (dvd_refl p) B) := by simp [Matrix.one_apply]
        _ = ∑ j, (∑ k, (Cmat.inv l k).val * (Cmat.val k j).val) • (b j).map (ZMod.castHom (dvd_refl p) B) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsum : L.val (∑ k, Cmat.inv l k * Cmat.val k j) = L.val (if l = j then (1 : L) else 0) :=
              congrArg L.val (by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun Cmat.inv_val l) j)
            have h1' : (∑ k, (Cmat.inv l k).val * (Cmat.val k j).val) = if l = j then (1 : B) else 0 := by
              have hsum' := hsum
              rw [map_sum] at hsum'
              have hL : (∑ k, (Cmat.inv l k).val * (Cmat.val k j).val) = L.val (if l = j then (1 : L) else 0) :=
                (Finset.sum_congr rfl fun k _ => (map_mul L.val _ _).symm).trans hsum'
              rw [hL]; by_cases hlj : l = j <;> simp [hlj]
            rw [show (1 : Matrix (Fin m) (Fin m) B) l j = ∑ k, (Cmat.inv l k).val * (Cmat.val k j).val by
              rw [h1', Matrix.one_apply]]
        _ = ∑ k, (Cmat.inv l k).val • e k := by
            simp_rw [he_eq, Finset.smul_sum, smul_smul, Finset.sum_smul]; rw [Finset.sum_comm]
    dsimp only; rw [hbl_eq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hqL_van : ∀ x ∈ G, eval (ICCDL.cdMat x.val x.inv) qL = 0 := fun x hx => by
    have hmem_x : x.val ∈ Submodule.span B (Set.range e) :=
      hsub_span (hb_span_all B x (fun s hs => (hS x).mp hx s hs)).1
    have h0 : ℓM x.val = 0 := Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact hℓ_e k)
      (map_zero _) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hmem_x
    rw [matrix_eq_sum_single x.val, map_sum] at h0
    simp only [map_sum, map_smul, smul_eq_mul] at h0
    simp only [qL, ICCDL.cdMat, map_sum, map_mul, eval_C, eval_X, ite_true]
    rw [← h0]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hd := hA qL hqL_van
  rw [V4LRU.AdDet.coeff1_eq_sum_pderiv] at hd
  change ∑ z : Z, eval (ICCDL.cdMat 1 1) (pderiv z qL) * ICCDL.cdMat A (-A) z = 0 at hd
  have hval : ∑ z : Z, eval (ICCDL.cdMat 1 1) (pderiv z qL) * ICCDL.cdMat A (-A) z = ℓM A := by
    conv_rhs => rw [matrix_eq_sum_single A, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hf0 : ∑ x : Fin n × Fin n, eval (ICCDL.cdMat 1 1) (pderiv (false, x) qL) *
        ICCDL.cdMat A (-A) (false, x) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        simp [qL, map_sum, pderiv_X]
    have ht : ∑ x : Fin n × Fin n, eval (ICCDL.cdMat 1 1) (pderiv (true, x) qL) *
        ICCDL.cdMat A (-A) (true, x) =
        ∑ a : Fin n, ∑ b : Fin n, A a b * ℓM (Matrix.single a b 1) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [qL, ICCDL.cdMat, ite_true, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X, Pi.single_apply]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]; · simp [mul_comm]
        · intro b' _ hb'; simp [hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b' _ => by simp [ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    simpa only [add_zero] using congrArg₂ (· + ·) ht hf0
  rw [hval] at hd; exact hℓ_A hd

private lemma eval_zero_map {σ R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    eval 0 (MvPolynomial.map φ p) = φ (eval 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p x ihp => simp [ihp]

private lemma ker_eq_zero_of_pivot {m s r' : ℕ} {F B : Type*} [Field F] [Field B] [Algebra F B]
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (J0F : Matrix (Fin s) (Fin s) F)
    (hJ0F_def : ∀ k j, J0F k j = eval 0 (pderiv (eqv (Sum.inr j)) (f k)))
    (hJ0F_det : IsUnit J0F.det)
    (cCol : Fin r' → Fin m ⊕ Fin m → F)
    (hcCol_f : ∀ j k, dirDeriv0 (cCol j) (f k) = 0)
    (hcCol_inl : ∀ i j, cCol j (eqv (Sum.inl i)) = if i = j then 1 else 0)
    (dB : Fin m ⊕ Fin m → B)
    (hdB_f : ∀ k, dirDeriv0 dB (MvPolynomial.map (algebraMap F B) (f k)) = 0) :
    ∀ z : Fin m ⊕ Fin m, dB z = ∑ j : Fin r', dB (eqv (Sum.inl j)) * algebraMap F B (cCol j z) := by
  let d' : Fin m ⊕ Fin m → B := fun z => dB z - ∑ j : Fin r', dB (eqv (Sum.inl j)) * algebraMap F B (cCol j z)
  have hd'_inl : ∀ i : Fin r', d' (eqv (Sum.inl i)) = 0 := fun i => by
    dsimp [d']; rw [Finset.sum_eq_single i]
    · simp [hcCol_inl]
    · intro j _ hj; simp [hcCol_inl, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hd'_inr : ∀ a : Fin s, d' (eqv (Sum.inr a)) = 0 := fun a => by
    have hker : ∀ k : Fin s, ∑ b : Fin s, algebraMap F B (J0F k b) * d' (eqv (Sum.inr b)) = 0 := fun k => by
      have h0 : dirDeriv0 d' (MvPolynomial.map (algebraMap F B) (f k)) = 0 := by
        have h1 : ∑ z, eval 0 (pderiv z (MvPolynomial.map (algebraMap F B) (f k))) * dB z = 0 := hdB_f k
        have h2 : ∑ z, ∑ j, eval 0 (pderiv z (MvPolynomial.map (algebraMap F B) (f k))) *
            (dB (eqv (Sum.inl j)) * algebraMap F B (cCol j z)) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hmap := dirDeriv0_map (algebraMap F B) (cCol j) (f k)
          rw [hcCol_f j k, map_zero] at hmap
          have hpull : ∑ z, eval 0 (pderiv z (MvPolynomial.map (algebraMap F B) (f k))) *
              (dB (eqv (Sum.inl j)) * algebraMap F B (cCol j z)) =
              dB (eqv (Sum.inl j)) * dirDeriv0 (algebraMap F B ∘ cCol j) (MvPolynomial.map (algebraMap F B) (f k)) := by
            unfold dirDeriv0; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp_apply]; ring
          rw [hpull, hmap, mul_zero]
        unfold dirDeriv0
        simp only [d', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [h1, h2, sub_self]
      unfold dirDeriv0 at h0
      rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type] at h0
      simp only [hd'_inl, mul_zero, Finset.sum_const_zero, zero_add] at h0
      refine (Finset.sum_congr rfl fun b _ => ?_).trans h0
      congr 1; rw [hJ0F_def k b, pderiv_map, eval_zero_map]
    have hdetB : IsUnit (J0F.map (algebraMap F B)).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hJ0F_det.map (algebraMap F B)
    calc d' (eqv (Sum.inr a)) = (1 : Matrix (Fin s) (Fin s) B).mulVec (fun b => d' (eqv (Sum.inr b))) a := by simp
      _ = ((J0F.map (algebraMap F B))⁻¹ * J0F.map (algebraMap F B)).mulVec (fun b => d' (eqv (Sum.inr b))) a := by
          rw [Matrix.nonsing_inv_mul _ hdetB]
      _ = ∑ k, (J0F.map (algebraMap F B))⁻¹ a k * ∑ b, algebraMap F B (J0F k b) * d' (eqv (Sum.inr b)) := by
          rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hker k, mul_zero]
  intro z
  obtain ⟨x, rfl⟩ := eqv.surjective z
  have h0 : d' (eqv x) = 0 := by cases x with | inl i => exact hd'_inl i | inr a => exact hd'_inr a
  exact sub_eq_zero.mp h0

/-- Any polynomial vanishing on `G` lies in the radical of `Ideal.span (S_B ∪ matrixUnitEqs)`,
hence vanishes at every point `g : (M_n(Ev))ˣ` satisfying `S` over any field extension `Ev` of `B`. -/
lemma eval_eq_zero_of_van_G {n : ℕ} {B Ev : Type} [Field B] [IsAlgClosed B] [Field Ev]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (ICCDL.cdMat g.val g.inv) q = 0)
    (inc : B →+* Ev)
    (q : MvPolynomial (Bool × Fin n × Fin n) B)
    (hq : ∀ x ∈ G, eval (ICCDL.cdMat x.val x.inv) q = 0)
    (g : (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hg : ∀ s ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat g.val g.inv) s = 0) :
    eval₂ inc (ICCDL.cdMat g.val g.inv) q = 0 := by
  let Z := Bool × Fin n × Fin n
  let I : Ideal (MvPolynomial Z B) :=
    Ideal.span ((MvPolynomial.map (Int.castRingHom B) '' S) ∪ ICCDL.matrixUnitEqs B n)
  have hmem_van : q ∈ MvPolynomial.vanishingIdeal B (MvPolynomial.zeroLocus B I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    have hmat : ∀ i j : Fin n,
        (∑ k : Fin n, a (true, i, k) * a (false, k, j)) = (if i = j then 1 else 0) ∧
        (∑ k : Fin n, a (false, i, k) * a (true, k, j)) = (if i = j then 1 else 0) := fun i j => by
      constructor
      · have hm : ((∑ k : Fin n, X (true, i, k) * X (false, k, j)) - (if i = j then 1 else 0) :
            MvPolynomial Z B) ∈ I := Ideal.subset_span (Or.inr ⟨i, j, Or.inl rfl⟩)
        have h0 := ha _ hm
        by_cases hij : i = j <;> simpa [aeval_eq_eval, hij, sub_eq_zero] using h0
      · have hm : ((∑ k : Fin n, X (false, i, k) * X (true, k, j)) - (if i = j then 1 else 0) :
            MvPolynomial Z B) ∈ I := Ideal.subset_span (Or.inr ⟨i, j, Or.inr rfl⟩)
        have h0 := ha _ hm
        by_cases hij : i = j <;> simpa [aeval_eq_eval, hij, sub_eq_zero] using h0
    let M1 : Matrix (Fin n) (Fin n) B := Matrix.of fun i j => a (true, i, j)
    let M2 : Matrix (Fin n) (Fin n) B := Matrix.of fun i j => a (false, i, j)
    let x : (Matrix (Fin n) (Fin n) B)ˣ :=
      ⟨M1, M2,
        by ext i j; simpa [M1, M2, Matrix.mul_apply, Matrix.one_apply] using (hmat i j).1,
        by ext i j; simpa [M1, M2, Matrix.mul_apply, Matrix.one_apply] using (hmat i j).2⟩
    have hcd : ICCDL.cdMat x.val x.inv = a := funext fun ⟨bl, i, j⟩ => by cases bl <;> rfl
    have hxG : x ∈ G := (hS x).mpr fun s hs => by
      have hm : MvPolynomial.map (Int.castRingHom B) s ∈ I :=
        Ideal.subset_span (Or.inl ⟨s, hs, rfl⟩)
      have h0 := ha _ hm
      rw [aeval_eq_eval, eval_map, ← hcd] at h0; exact h0
    rw [aeval_eq_eval, ← hcd]; exact hq x hxG
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem_van
  obtain ⟨N, hN⟩ := hmem_van
  have hvan_I : ∀ p ∈ I, eval₂Hom inc (ICCDL.cdMat g.val g.inv) p = 0 := fun p hp => by
    refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hp
    rintro p (⟨s, hs, rfl⟩ | ⟨i, j, rfl | rfl⟩)
    · change eval₂ inc _ _ = 0
      rw [eval₂_map, show inc.comp (Int.castRingHom B) = Int.castRingHom Ev from RingHom.ext_int _ _]
      exact hg s hs
    · have := congrFun (congrFun g.val_inv i) j
      by_cases hij : i = j <;>
        simpa [Matrix.mul_apply, Matrix.one_apply, ICCDL.cdMat, hij, sub_eq_zero] using this
    · have := congrFun (congrFun g.inv_val i) j
      by_cases hij : i = j <;>
        simpa [Matrix.mul_apply, Matrix.one_apply, ICCDL.cdMat, hij, sub_eq_zero] using this
  have hpow0 : (eval₂Hom inc (ICCDL.cdMat g.val g.inv) q) ^ N = 0 := by
    rw [← map_pow]; exact hvan_I (q ^ N) hN
  by_cases hN0 : N = 0
  · subst hN0; simp at hpow0
  · exact (pow_eq_zero_iff hN0).mp hpow0

private lemma ad_conj_poly {n : ℕ} {B : Type*} [CommRing B]
    (x : (Matrix (Fin n) (Fin n) B)ˣ) (M : Matrix (Fin n) (Fin n) B) (a b : Fin n) :
    ∑ c : Fin n, ∑ d : Fin n, Polynomial.C (x.val a c * x.inv d b) *
        (Polynomial.C ((1 : Matrix (Fin n) (Fin n) B) c d) + Polynomial.X * Polynomial.C (M c d)) =
      Polynomial.C ((1 : Matrix (Fin n) (Fin n) B) a b) +
        Polynomial.X * Polynomial.C ((x.val * M * x.inv) a b) := by
  have h1 : ∀ N : Matrix (Fin n) (Fin n) B,
      ∑ c : Fin n, ∑ d : Fin n, x.val a c * x.inv d b * N c d = (x.val * N * x.inv) a b := fun N => by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => mul_right_comm _ _ _
  have hsplit : ∑ c : Fin n, ∑ d : Fin n, Polynomial.C (x.val a c * x.inv d b) *
      (Polynomial.C ((1 : Matrix (Fin n) (Fin n) B) c d) + Polynomial.X * Polynomial.C (M c d)) =
      Polynomial.C (∑ c, ∑ d, x.val a c * x.inv d b * (1 : Matrix (Fin n) (Fin n) B) c d) +
      Polynomial.X * Polynomial.C (∑ c, ∑ d, x.val a c * x.inv d b * M c d) := by
    simp only [mul_add, Finset.sum_add_distrib, map_sum, map_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hsplit, h1 1, h1 M, Matrix.mul_one, x.val_inv]

private lemma ad_equiv_of_basis {n r' : ℕ} {B Ev : Type} [Field B] [IsAlgClosed B] [Field Ev]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (ICCDL.cdMat g.val g.inv) q = 0)
    (inc : B →+* Ev)
    (v : Fin r' → Matrix (Fin n) (Fin n) B)
    (hv_mem : ∀ j, v j ∈ V4LRU.AdDet.lieG G)
    (hv_span : ∀ A ∈ V4LRU.AdDet.lieG G, A ∈ Submodule.span B (Set.range v))
    (ℓ : Fin r' → Matrix (Fin n) (Fin n) B →ₗ[B] B)
    (hdual : ∀ i j, ℓ i (v j) = if j = i then 1 else 0)
    (g : (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hg : ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat g.val g.inv) q = 0)
    (j : Fin r') :
    let Mg : Matrix (Fin r') (Fin r') Ev := Matrix.of fun i j =>
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        inc (ℓ i (Matrix.single a b 1) * v j c d) * g.val a c * g.inv d b
    g.val * (v j).map inc * g.inv = ∑ i : Fin r', Mg i j • (v i).map inc := by
  intro Mg
  let Z := Bool × Fin n × Fin n
  have hkill_ev : ∀ (ℓM : Matrix (Fin n) (Fin n) B →ₗ[B] B), (∀ i, ℓM (v i) = 0) →
      ∑ a : Fin n, ∑ b : Fin n, inc (ℓM (Matrix.single a b 1)) * (g.val * (v j).map inc * g.inv) a b = 0 := by
    intro ℓM hℓM
    let qℓ : MvPolynomial Z B := ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      C (ℓM (Matrix.single a b 1) * v j c d) * X (true, a, c) * X (false, d, b)
    have hqℓ_van : ∀ x ∈ G, eval (ICCDL.cdMat x.val x.inv) qℓ = 0 := fun x hx => by
      have had_mem : x.val * v j * x.inv ∈ V4LRU.AdDet.lieG G := fun q hq => by
        let gx : Z → MvPolynomial Z B := fun z =>
          if z.1 then ∑ c : Fin n, ∑ d : Fin n, C (x.val z.2.1 c * x.inv d z.2.2) * X (true, c, d)
          else ∑ c : Fin n, ∑ d : Fin n, C (x.val z.2.1 c * x.inv d z.2.2) * X (false, c, d)
        let qx : MvPolynomial Z B := eval₂ (C.comp (RingHom.id B)) gx q
        have hqx_van : ∀ y ∈ G, eval (ICCDL.cdMat y.val y.inv) qx = 0 := fun y hy => by
          have h0 : eval₂ (RingHom.id B) (ICCDL.cdMat (x * y * x⁻¹).val (x * y * x⁻¹).inv) q = 0 :=
            hq (x * y * x⁻¹) (G.mul_mem (G.mul_mem hx hy) (G.inv_mem hx))
          have heq : eval (ICCDL.cdMat y.val y.inv) qx =
              eval₂ (RingHom.id B) (ICCDL.cdMat (x * y * x⁻¹).val (x * y * x⁻¹).inv) q := by
            change eval₂ (RingHom.id B) (ICCDL.cdMat y.val y.inv) (eval₂ (C.comp (RingHom.id B)) gx q) = _
            rw [eval₂_eval₂]
            have hgx : (fun z : Z => eval₂ (RingHom.id B) (ICCDL.cdMat y.val y.inv) (gx z)) =
                ICCDL.cdMat (x * y * x⁻¹).val (x * y * x⁻¹).inv := funext fun ⟨bl, a, b⟩ => by
              cases bl
              · have hinv : (x * y * x⁻¹).inv = x.val * y.inv * x.inv :=
                  congrArg Units.val (show (x * y * x⁻¹)⁻¹ = x * y⁻¹ * x⁻¹ by group)
                dsimp only [gx, ICCDL.cdMat]
                rw [if_neg Bool.false_ne_true]
                simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.id_apply]
                change ∑ c, ∑ d, x.val a c * x.inv d b * y.inv c d = (x * y * x⁻¹).inv a b
                rw [hinv, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_right_comm _ _ _
              · dsimp only [gx, ICCDL.cdMat]
                rw [if_pos rfl]
                simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.id_apply]
                change ∑ c, ∑ d, x.val a c * x.inv d b * y.val c d = (x.val * y.val * x.inv) a b
                rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_right_comm _ _ _
            rw [hgx]; rfl
          rwa [heq]
        have hd := hv_mem j qx hqx_van
        have heq_p : eval₂ Polynomial.C (fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
            Polynomial.X * Polynomial.C (ICCDL.cdMat (x.val * v j * x.inv) (-(x.val * v j * x.inv)) z)) q =
            eval₂ Polynomial.C (fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
              Polynomial.X * Polynomial.C (ICCDL.cdMat (v j) (-v j) z)) qx := by
          dsimp [qx]; rw [eval₂_eval₂]
          have hgx : (fun z : Z => eval₂ Polynomial.C
              (fun w => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 w) +
                Polynomial.X * Polynomial.C (ICCDL.cdMat (v j) (-v j) w)) (gx z)) =
              fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
                Polynomial.X * Polynomial.C (ICCDL.cdMat (x.val * v j * x.inv) (-(x.val * v j * x.inv)) z) :=
            funext fun ⟨bl, a, b⟩ => by
              cases bl
              · dsimp only [gx, ICCDL.cdMat]; simp only [Bool.false_eq_true, ite_false, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
                have h := ad_conj_poly x (-v j) a b
                rw [Matrix.mul_neg, Matrix.neg_mul] at h
                exact h
              · dsimp only [gx, ICCDL.cdMat]; simp only [ite_true, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
                exact ad_conj_poly x (v j) a b
          rw [hgx]; exact congrArg (fun φ => eval₂ φ _ q) (RingHom.ext fun c => by simp)
        change (eval₂ Polynomial.C (fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
          Polynomial.X * Polynomial.C (ICCDL.cdMat (x.val * v j * x.inv) (-(x.val * v j * x.inv)) z)) q).coeff 1 = 0
        rw [heq_p]; exact hd
      have h0 : ℓM (x.val * v j * x.inv) = 0 := Submodule.span_induction
        (by rintro _ ⟨i, rfl⟩; exact hℓM i) (map_zero _)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) (hv_span _ had_mem)
      conv_rhs at h0 => skip
      have h0' : ∑ a, ∑ b, (x.val * v j * x.inv) a b * ℓM (Matrix.single a b 1) = 0 := by
        rw [matrix_eq_sum_single (x.val * v j * x.inv), map_sum] at h0
        simpa only [map_sum, map_smul, smul_eq_mul] using h0
      rw [← h0']; simp only [qℓ, ICCDL.cdMat, ite_true, ite_false, Bool.false_eq_true, map_sum, map_mul,
        eval_C, eval_X, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
    have h0 := eval_eq_zero_of_van_G S G hS inc qℓ hqℓ_van g hg
    rw [← h0]; simp only [qℓ, ICCDL.cdMat, ite_true, ite_false, Bool.false_eq_true, eval₂_sum, eval₂_mul,
      eval₂_C, eval₂_X, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
  ext a₀ b₀
  let f0 : Matrix (Fin n) (Fin n) B →ₗ[B] B :=
    { toFun := fun M => M a₀ b₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hf0_ap : ∀ M, f0 M = M a₀ b₀ := fun _ => rfl
  let g0 : Matrix (Fin n) (Fin n) B →ₗ[B] B := f0 - ∑ i : Fin r', f0 (v i) • ℓ i
  have hg0_kill : ∀ i : Fin r', g0 (v i) = 0 := fun i => by
    simp only [g0, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hdual]; simp
  have h1 := hkill_ev g0 hg0_kill
  have hg0_eq : ∀ a b : Fin n, g0 (Matrix.single a b 1) =
      f0 (Matrix.single a b 1) - ∑ i : Fin r', v i a₀ b₀ * ℓ i (Matrix.single a b 1) := fun a b => by
    simp only [g0, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hf0_ap]
  simp only [hg0_eq, map_sub, map_sum, map_mul, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib] at h1
  have hLHS : ∑ a : Fin n, ∑ b : Fin n, inc (f0 (Matrix.single a b 1)) * (g.val * (v j).map inc * g.inv) a b =
      (g.val * (v j).map inc * g.inv) a₀ b₀ := by
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single b₀]
      · rw [hf0_ap, Matrix.single_apply_same, map_one, one_mul]
      · intro b' _ hb'; rw [hf0_ap, Matrix.single_apply, if_neg (fun h => hb' h.2), map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ b₀) h
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun b' _ => by
        rw [hf0_ap, Matrix.single_apply, if_neg (fun h => ha' h.1), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hRHS : ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin r',
      inc (v i a₀ b₀) * inc (ℓ i (Matrix.single a b 1)) * (g.val * (v j).map inc * g.inv) a b =
      (∑ i : Fin r', Mg i j • (v i).map inc) a₀ b₀ := by
    trans ∑ i : Fin r', inc (v i a₀ b₀) *
        ∑ a : Fin n, ∑ b : Fin n, inc (ℓ i (Matrix.single a b 1)) * (g.val * (v j).map inc * g.inv) a b
    · trans ∑ a : Fin n, ∑ i : Fin r', ∑ b : Fin n,
          inc (v i a₀ b₀) * inc (ℓ i (Matrix.single a b 1)) * (g.val * (v j).map inc * g.inv) a b
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]; congr 1
      simp only [Mg, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, map_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hLHS, hRHS] at h1
  exact sub_eq_zero.mp h1

private lemma dual_basis_of_e {n m : ℕ} {F B : Type} [Field F] [Field B] [Algebra F B]
    (L : IntermediateField F B)
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_li_L : LinearIndependent L (fun k i j => (⟨e k i j, he_L k i j⟩ : L))) :
    ∃ coeffE_L : Fin m → Matrix (Fin n) (Fin n) L,
      ∀ k l, ∑ i : Fin n, ∑ j : Fin n, (coeffE_L k i j).val * e l i j = if l = k then 1 else 0 := by
  classical
  obtain ⟨W1, hc1⟩ := Submodule.exists_isCompl (Submodule.span L (Set.range (fun k i j => (⟨e k i j, he_L k i j⟩ : L))))
  let bb := Module.Basis.span he_li_L
  let p0 := Submodule.projectionOnto _ W1 hc1
  refine ⟨fun k i j => (bb.coord k).comp p0 (Matrix.single i j 1), fun k l => ?_⟩
  have hdecomp : (fun i j => (⟨e l i j, he_L l i j⟩ : L)) =
      ∑ i, ∑ j, (⟨e l i j, he_L l i j⟩ : L) • Matrix.single i j (1 : L) := by
    ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · rw [Matrix.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'; rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun j' _ => by simp [hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  have h1 : ((bb.coord k).comp p0) (fun i j => ⟨e l i j, he_L l i j⟩) = if l = k then 1 else 0 := by
    have hp : p0 (fun i j => ⟨e l i j, he_L l i j⟩) = bb l := by
      apply Subtype.ext
      have := Submodule.projectionOnto_apply_left hc1
        (⟨fun i j => ⟨e l i j, he_L l i j⟩, Submodule.subset_span ⟨l, rfl⟩⟩)
      exact (congrArg Subtype.val this).trans (by simp [bb])
    change bb.repr (p0 (fun i j => ⟨e l i j, he_L l i j⟩)) k = _
    rw [hp, bb.repr_self, Finsupp.single_apply]
  let ℓL : Matrix (Fin n) (Fin n) L →ₗ[L] L := (bb.coord k).comp p0
  have hstep : ℓL (∑ i : Fin n, ∑ j : Fin n, (⟨e l i j, he_L l i j⟩ : L) • Matrix.single i j (1 : L)) =
      ∑ i : Fin n, ∑ j : Fin n, (⟨e l i j, he_L l i j⟩ : L) * ℓL (Matrix.single i j 1) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have h2' : (∑ i : Fin n, ∑ j : Fin n, (⟨e l i j, he_L l i j⟩ : L) * ℓL (Matrix.single i j 1)).val =
      (if l = k then (1 : L) else 0).val :=
    congrArg (fun x : L => x.val) (hstep.symm.trans (by rw [← hdecomp]; exact h1))
  change ∑ i, ∑ j, (ℓL (Matrix.single i j 1)).val * e l i j = _
  have hl : (∑ i : Fin n, ∑ j : Fin n, (⟨e l i j, he_L l i j⟩ : L) * ℓL (Matrix.single i j 1)).val =
      ∑ i : Fin n, ∑ j : Fin n, e l i j * (ℓL (Matrix.single i j 1)).val := by
    change L.val (∑ i, ∑ j, _) = _; simp only [map_sum, map_mul]; rfl
  have hr : (if l = k then (1 : L) else 0).val = if l = k then (1 : B) else 0 := by
    by_cases hlk : l = k <;> simp [hlk]
  rw [hl, hr] at h2'; rw [← h2']
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Construct the Lie algebra basis `v : Fin r' → M_n(B)` of `lieG G`, its dual functionals
`ℓ : Fin r' → M_n(B) →ₗ[B] B`, and the adjoint matrix `M_g`, proving `hv_mem`, `hv_li`, `hv_span`,
`hdual`, `hAd_span`, and `det M_g = 1`. -/
theorem lieG_basis_and_ad_det {p n r m s r' : ℕ} [Fact p.Prime]
    {F K Ev : Type} [Field F] [Field K] [Field Ev]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    [Valued K (WithZero (Multiplicative ℤ))]
    {Γv : Type} [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (hmd : V4LRU.RootData.Model (AlgebraicClosure F) G w D)
    (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (ICCDL.cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    (L : IntermediateField F (AlgebraicClosure F))
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_li_L : LinearIndependent L (fun k i j => (⟨e k i j, he_L k i j⟩ : L)))
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F)))
    (J0 : Ideal (MvPolynomial (Bool × Fin n × Fin n) (ZMod p)))
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (Ggen : Finset (MvPolynomial (Fin m ⊕ Fin m) F))
    (ΨB : (Fin m ⊕ Fin m) → MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F))
    (eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m))
    (hJ0F_det : IsUnit (Matrix.of fun k j : Fin s => eval 0 (pderiv (eqv (Sum.inr j)) (f k))).det)
    (hJ0_eq_vn : ∀ q : MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F),
      q ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))) ↔
      ∀ g ∈ G, eval (ICCDL.cdMat g.val g.inv) q = 0)
    (hmat_in : ∀ q ∈ ICCDL.matrixUnitEqs (AlgebraicClosure F) n,
      eval₂Hom C (fun z : Bool × Fin n × Fin n =>
        if z.1 then C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
        else C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)) q ∈
        Q_F.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
    (hQF_ev0 : ∀ q ∈ Q_F, eval 0 q = 0)
    (hf_mem : ∀ k, f k ∈ Q_F)
    (hGgen : Q_F = Ideal.span (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F)))
    (hGgen_clear : ∀ h ∈ Ggen, ∃ δ : MvPolynomial (Fin m ⊕ Fin m) (AlgebraicClosure F),
      eval 0 δ ≠ 0 ∧
      δ * MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h ∈
        Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (f k)))
    (hΦΨ : ∀ x : Fin m ⊕ Fin m,
      eval₂Hom C (fun z : Bool × Fin n × Fin n =>
        if z.1 then C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
        else C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) z.2.1 z.2.2) +
            ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)) (ΨB x) = X x)
    (hQ_to_J0 : ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))),
      eval₂ C ΨB h ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))))
    (hΨ_ev1 : ∀ x : Fin m ⊕ Fin m,
      eval (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) 1) (ΨB x) = 0)
    (inc : AlgebraicClosure F →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F (AlgebraicClosure F) x))
    {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ k : ℤ, Valued.v x ≤ WithZero.exp k → Valued.v (ι x) ≤ γ ^ (-k))
    (harch : ∀ y : Ev, y ≠ 0 → ∃ k : ℕ, γ ^ k < Valued.v y ∧ Valued.v y < γ ^ (-(k : ℤ)))
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (hπ_ι : Valued.v (ι π.val) = γ)
    (vStar : (Fin r' → K) → Fin s → K)
    (M0 C1 : ℕ)
    (hvStar_approx : ∀ u : Fin r' → K, ∀ M : ℕ, max M0 C1 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let fK := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
      let J0K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
      let v1 := fun a : Fin s => eval u (-∑ b : Fin s, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
      ∀ a, Valued.v (vStar u a - v1 a) ≤ WithZero.exp (-((M : ℤ) * 2 - C1)))
    (hxOf_S : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let wK := fun z : Fin m ⊕ Fin m => Sum.elim u (vStar u) (eqv.symm z)
      let A1 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inl k)) • (e k).map inc
      let A2 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inr k)) • (e k).map inc
      A1 * A2 = 1 ∧ A2 * A1 = 1 ∧
        ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat A1 A2) q = 0) :
    let B := AlgebraicClosure F
    let J0F : Matrix (Fin s) (Fin s) F :=
      Matrix.of fun k j => eval 0 (pderiv (eqv (Sum.inr j)) (f k))
    ∃ (cCol : Fin r' → (Fin m ⊕ Fin m → F))
      (coeffE_L : Fin m → Matrix (Fin n) (Fin n) L)
      (ℓ : Fin r' → Matrix (Fin n) (Fin n) B →ₗ[B] B),
      let v : Fin r' → Matrix (Fin n) (Fin n) B := fun j =>
        ∑ k : Fin m, algebraMap F B (cCol j (Sum.inl k)) • e k
      (∀ j i, cCol j (eqv (Sum.inl i)) = if i = j then 1 else 0) ∧
      (∀ j a, cCol j (eqv (Sum.inr a)) = -∑ b : Fin s, J0F⁻¹ a b * eval 0 (pderiv (eqv (Sum.inl j)) (f b))) ∧
      (∀ j k, cCol j (Sum.inr k) = -cCol j (Sum.inl k)) ∧
      (∀ k l, ∑ i : Fin n, ∑ j : Fin n, (coeffE_L k i j).val * e l i j = if l = k then 1 else 0) ∧
      (∀ i j, ℓ i (v j) = if j = i then 1 else 0) ∧
      (∀ i M, ℓ i M = match eqv (Sum.inl i) with
        | Sum.inl k => ∑ a : Fin n, ∑ b : Fin n, (coeffE_L k a b).val * M a b
        | Sum.inr k => -∑ a : Fin n, ∑ b : Fin n, (coeffE_L k a b).val * M a b) ∧
      (∀ j, v j ∈ V4LRU.AdDet.lieG G) ∧
      LinearIndependent B v ∧
      (∀ A ∈ V4LRU.AdDet.lieG G, A ∈ Submodule.span B (Set.range v)) ∧
      (∀ g : (Matrix (Fin n) (Fin n) Ev)ˣ,
        (∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat g.val g.inv) q = 0) →
        let Mg : Matrix (Fin r') (Fin r') Ev := Matrix.of fun i j =>
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            inc (ℓ i (Matrix.single a b 1) * v j c d) * g.val a c * g.inv d b
        Mg.det = 1 ∧
        ∀ j : Fin r', g.val * (v j).map inc * g.inv = ∑ i : Fin r', Mg i j • (v i).map inc) := by
  classical
  let B := AlgebraicClosure F
  let Z := Bool × Fin n × Fin n
  let J0F : Matrix (Fin s) (Fin s) F :=
    Matrix.of fun k j => eval 0 (pderiv (eqv (Sum.inr j)) (f k))
  let cCol : Fin r' → (Fin m ⊕ Fin m → F) := fun j z =>
    match eqv.symm z with
    | Sum.inl i => if i = j then 1 else 0
    | Sum.inr a => -∑ b : Fin s, J0F⁻¹ a b * eval 0 (pderiv (eqv (Sum.inl j)) (f b))
  let v : Fin r' → Matrix (Fin n) (Fin n) B := fun j =>
    ∑ k : Fin m, algebraMap F B (cCol j (Sum.inl k)) • e k
  let φB : Z → MvPolynomial (Fin m ⊕ Fin m) B := fun z =>
    if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
    else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)
  let ΦB : MvPolynomial Z B →+* MvPolynomial (Fin m ⊕ Fin m) B := eval₂Hom C φB
  -- Step 1: cCol j kills dirDeriv0 of every f k, hence every h ∈ Q_F.map (map algebraMap)
  have hcCol_f : ∀ j k, dirDeriv0 (cCol j) (f k) = 0 := fun j k => by
    unfold dirDeriv0
    rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin r', eval 0 (pderiv (eqv (Sum.inl i)) (f k)) * cCol j (eqv (Sum.inl i)) =
        eval 0 (pderiv (eqv (Sum.inl j)) (f k)) := by
      rw [Finset.sum_eq_single j]
      · simp [cCol]
      · intro i _ hi; simp [cCol, hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 : ∑ a : Fin s, eval 0 (pderiv (eqv (Sum.inr a)) (f k)) * cCol j (eqv (Sum.inr a)) =
        -eval 0 (pderiv (eqv (Sum.inl j)) (f k)) := by
      calc _ = ∑ a : Fin s, J0F k a * (-∑ b : Fin s, J0F⁻¹ a b * eval 0 (pderiv (eqv (Sum.inl j)) (f b))) :=
            Finset.sum_congr rfl fun a _ => by simp [J0F, cCol]
        _ = -∑ b : Fin s, (J0F * J0F⁻¹) k b * eval 0 (pderiv (eqv (Sum.inl j)) (f b)) := by
            simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = -eval 0 (pderiv (eqv (Sum.inl j)) (f k)) := by
            rw [Matrix.mul_nonsing_inv J0F hJ0F_det]; simp [Matrix.one_apply]
    rw [h1, h2, add_neg_cancel]
  have hcCol_QF : ∀ j, ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F B)),
      dirDeriv0 (algebraMap F B ∘ cCol j) h = 0 := fun j h hh => by
    have hspan_f : ∀ r ∈ Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F B) (f k)),
        dirDeriv0 (algebraMap F B ∘ cCol j) r = 0 := fun r hr => by
      refine Submodule.span_induction ?_ (by simp [dirDeriv0])
        (fun _ _ _ _ h1 h2 => by rw [dirDeriv0_add, h1, h2, add_zero])
        (fun a b hb h1 => by
          rw [smul_eq_mul, dirDeriv0_mul, h1, mul_zero, zero_add]
          have h0 : eval 0 b = 0 := Submodule.span_induction
            (by rintro _ ⟨k, rfl⟩; rw [eval_zero_map, hQF_ev0 (f k) (hf_mem k), map_zero])
            (map_zero _) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
            (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hb
          rw [h0, mul_zero]) hr
      rintro _ ⟨k, rfl⟩
      rw [dirDeriv0_map, hcCol_f j k, map_zero]
    have hGgen_zero : ∀ h0 ∈ Ggen, dirDeriv0 (algebraMap F B ∘ cCol j) (MvPolynomial.map (algebraMap F B) h0) = 0 := by
      intro h0 hh0
      obtain ⟨δ, hδ0, hmem⟩ := hGgen_clear h0 hh0
      have hd := hspan_f _ hmem
      rw [dirDeriv0_mul] at hd
      have hh0_ev : eval 0 (MvPolynomial.map (algebraMap F B) h0) = 0 := by
        rw [eval_zero_map, hQF_ev0 h0 (hGgen ▸ Ideal.subset_span hh0), map_zero]
      rw [hh0_ev, mul_zero, add_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hδ0
    have hQF_evB : ∀ q ∈ Q_F.map (MvPolynomial.map (algebraMap F B)), eval 0 q = 0 := fun q hq =>
      Submodule.span_induction (by
        rintro _ ⟨r, hr, rfl⟩
        rw [eval_zero_map, hQF_ev0 r hr, map_zero])
        (map_zero _) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun a _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hq
    have hmap_span : Q_F.map (MvPolynomial.map (algebraMap F B)) =
        Ideal.span ((MvPolynomial.map (algebraMap F B)) '' (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F))) := by
      rw [hGgen, Ideal.map_span]
    rw [hmap_span] at hh
    refine Submodule.span_induction ?_ (by simp [dirDeriv0])
      (fun _ _ _ _ h1 h2 => by rw [dirDeriv0_add, h1, h2, add_zero])
      (fun a b hb h1 => by
        rw [smul_eq_mul, dirDeriv0_mul, h1, mul_zero, zero_add]
        have hb' : b ∈ Q_F.map (MvPolynomial.map (algebraMap F B)) := hmap_span.symm ▸ hb
        rw [hQF_evB b hb', mul_zero]) hh
    rintro _ ⟨h0, hh0, rfl⟩
    exact hGgen_zero h0 hh0
  -- Step 2: Dual basis coeffE_L to e over L (hence e is linearly independent over B)
  obtain ⟨coeffE_L, hdual_e⟩ := dual_basis_of_e L e he_L he_li_L
  have he_li_B : LinearIndependent B e := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    let ℓB : Matrix (Fin n) (Fin n) B →ₗ[B] B :=
      { toFun := fun M => ∑ i, ∑ j, (coeffE_L k i j).val * M i j
        map_add' := fun M1 M2 => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s M => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
    have := congrArg ℓB hc
    rw [map_sum, map_zero] at this
    simp_rw [map_smul, smul_eq_mul] at this
    have hℓB_e : ∀ l, ℓB (e l) = if l = k then 1 else 0 := hdual_e k
    simp_rw [hℓB_e] at this
    simpa using this
  -- Step 3: cCol j (Sum.inr k) = -cCol j (Sum.inl k) from matrixUnitEqs
  have hcCol_neg : ∀ j k, cCol j (Sum.inr k) = -cCol j (Sum.inl k) := fun j => by
    have hsum0 : ∑ k : Fin m, algebraMap F B (cCol j (Sum.inl k) + cCol j (Sum.inr k)) • e k = 0 := by
      ext a b
      have hm := hmat_in _ ⟨a, b, Or.inl rfl⟩
      have hd := hcCol_QF j _ hm
      have hval : dirDeriv0 (algebraMap F B ∘ cCol j)
          (ΦB ((∑ t : Fin n, X (true, a, t) * X (false, t, b)) - if a = b then 1 else 0)) =
          ∑ k : Fin m, algebraMap F B (cCol j (Sum.inl k) + cCol j (Sum.inr k)) * e k a b := by
        rw [map_sub, map_sum]
        have hsub : dirDeriv0 (algebraMap F B ∘ cCol j)
            ((∑ t : Fin n, ΦB (X (true, a, t) * X (false, t, b))) - ΦB (if a = b then 1 else 0)) =
            ∑ t : Fin n, dirDeriv0 (algebraMap F B ∘ cCol j) (φB (true, a, t) * φB (false, t, b)) := by
          rw [sub_eq_add_neg, dirDeriv0_add, dirDeriv0_sum]
          have hconst : dirDeriv0 (algebraMap F B ∘ cCol j) (-ΦB (if a = b then 1 else 0)) = 0 := by
            by_cases hab : a = b <;> simp [hab, dirDeriv0]
          rw [hconst, add_zero]
          refine Finset.sum_congr rfl fun t _ => by simp [ΦB, map_mul]
        rw [hsub]
        have hev : ∀ (bl : Bool) (i1 i2 : Fin n),
            eval 0 (φB (bl, i1, i2)) = (1 : Matrix (Fin n) (Fin n) B) i1 i2 := fun bl i1 i2 => by
          cases bl <;> simp [φB, map_add, map_sum, map_mul]
        have hdv : ∀ (bl : Bool) (i1 i2 : Fin n),
            dirDeriv0 (algebraMap F B ∘ cCol j) (φB (bl, i1, i2)) =
            ∑ k : Fin m, e k i1 i2 * algebraMap F B (cCol j (if bl then Sum.inl k else Sum.inr k)) :=
          fun bl i1 i2 => by
            cases bl <;> simp [φB, dirDeriv0_add, dirDeriv0_C, dirDeriv0_sum, dirDeriv0_mul, dirDeriv0_X]
        have ht : ∀ t : Fin n, dirDeriv0 (algebraMap F B ∘ cCol j) (φB (true, a, t) * φB (false, t, b)) =
            (if a = t then ∑ k, e k t b * algebraMap F B (cCol j (Sum.inr k)) else 0) +
            (if t = b then ∑ k, e k a t * algebraMap F B (cCol j (Sum.inl k)) else 0) := fun t => by
          rw [dirDeriv0_mul, hev true a t, hev false t b, hdv true a t, hdv false t b]
          by_cases h1 : a = t <;> by_cases h2 : t = b <;> simp [Matrix.one_apply, h1, h2]
        simp_rw [ht, Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq Finset.univ a, Finset.sum_ite_eq' Finset.univ b]
        simp only [Finset.mem_univ, ite_true, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by rw [map_add]; ring
      rw [hval] at hd
      simpa [Matrix.sum_apply] using hd
    intro k
    have h0 := (algebraMap F B).injective ((Fintype.linearIndependent_iff.mp he_li_B _ hsum0 k).trans (map_zero _).symm)
    exact eq_neg_of_add_eq_zero_right h0
  -- Step 4: Construct ℓ i dual to v j
  let ℓ : Fin r' → Matrix (Fin n) (Fin n) B →ₗ[B] B := fun i =>
    match eqv (Sum.inl i) with
    | Sum.inl k =>
      { toFun := fun M => ∑ a, ∑ b, (coeffE_L k a b).val * M a b
        map_add' := fun M1 M2 => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun s M => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
    | Sum.inr k =>
      { toFun := fun M => -∑ a, ∑ b, (coeffE_L k a b).val * M a b
        map_add' := fun M1 M2 => by simp [mul_add, Finset.sum_add_distrib]; abel
        map_smul' := fun s M => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
          congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  have hℓ_eq : ∀ i M, ℓ i M = match eqv (Sum.inl i) with
      | Sum.inl k => ∑ a : Fin n, ∑ b : Fin n, (coeffE_L k a b).val * M a b
      | Sum.inr k => -∑ a : Fin n, ∑ b : Fin n, (coeffE_L k a b).val * M a b := fun i M => by
    dsimp only [ℓ]; cases eqv (Sum.inl i) <;> rfl
  have hdual : ∀ i j, ℓ i (v j) = if j = i then 1 else 0 := fun i j => by
    have hcoeff_v : ∀ k, ∑ a, ∑ b, (coeffE_L k a b).val * v j a b = algebraMap F B (cCol j (Sum.inl k)) := fun k => by
      simp only [v, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      calc ∑ a, ∑ b, ∑ l, (coeffE_L k a b).val * (algebraMap F B (cCol j (Sum.inl l)) * e l a b)
          = ∑ l, algebraMap F B (cCol j (Sum.inl l)) * ∑ a, ∑ b, (coeffE_L k a b).val * e l a b := by
            trans ∑ a, ∑ l, ∑ b, (coeffE_L k a b).val * (algebraMap F B (cCol j (Sum.inl l)) * e l a b)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = algebraMap F B (cCol j (Sum.inl k)) := by
            simp_rw [hdual_e]; simp
    dsimp [ℓ]
    cases he : eqv (Sum.inl i) with
    | inl k =>
      change ∑ a, ∑ b, (coeffE_L k a b).val * v j a b = _
      rw [hcoeff_v k]
      have : cCol j (Sum.inl k) = if i = j then 1 else 0 := by
        have hsymm : eqv.symm (Sum.inl k) = Sum.inl i := by rw [← he, Equiv.symm_apply_apply]
        simp [cCol, hsymm]
      rw [this]; by_cases hij : i = j <;> simp [hij, eq_comm]
    | inr k =>
      change -∑ a, ∑ b, (coeffE_L k a b).val * v j a b = _
      rw [hcoeff_v k, ← map_neg, ← hcCol_neg j k]
      have hsymm : eqv.symm (Sum.inr k) = Sum.inl i := by rw [← he, Equiv.symm_apply_apply]
      have : cCol j (Sum.inr k) = if i = j then 1 else 0 := by simp [cCol, hsymm]
      rw [this]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hv_li : LinearIndependent B v := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have := congrArg (ℓ j) hc
    rw [map_sum, map_zero] at this
    simp_rw [map_smul, smul_eq_mul, hdual] at this
    simpa using this
  -- Step 5: v j ∈ lieG G using LocalVanish.vanishing_nhd_mem_span_f_add_sq
  have hv_mem : ∀ j, v j ∈ V4LRU.AdDet.lieG G := fun j q hq => by
    let fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
    let fE : Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev := fun k =>
      rename eqv.symm (MvPolynomial.map (inc.comp (algebraMap F B)) (f k))
    have hfK_map : ∀ k, MvPolynomial.map ι (fK k) = fE k := fun k => by
      dsimp [fK, fE]; rw [MvPolynomial.map_rename, MvPolynomial.map_map]
      rw [show ι.comp eF = inc.comp (algebraMap F B) from RingHom.ext hι_eF]
    have hfK0 : ∀ k, eval 0 (fK k) = 0 := fun k => by
      dsimp [fK]; rw [eval_rename, show (0 : Fin r' ⊕ Fin s → K) ∘ eqv.symm = 0 from rfl,
        eval_zero_map, hQF_ev0 (f k) (hf_mem k), map_zero]
    let J0K : Matrix (Fin s) (Fin s) K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
    have hJ0K_eq : J0K = J0F.map eF := by
      ext b a; dsimp [J0K, J0F, fK]
      have hdir : eval 0 (pderiv (Sum.inr a) (rename eqv.symm (MvPolynomial.map eF (f b)))) =
          dirDeriv0 (Pi.single (Sum.inr a) (1 : K)) (rename eqv.symm (MvPolynomial.map eF (f b))) := by
        unfold dirDeriv0; rw [Finset.sum_eq_single (Sum.inr a)]
        · simp
        · intro t _ ht; simp [Pi.single_apply, ht]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdir, dirDeriv0_rename]
      rw [show (Pi.single (Sum.inr a) (1 : K) : Fin r' ⊕ Fin s → K) ∘ eqv.symm =
          eF ∘ (fun z => if z = eqv (Sum.inr a) then (1 : F) else 0) from funext fun z => by
            by_cases hz : z = eqv (Sum.inr a)
            · subst hz; simp
            · have : eqv.symm z ≠ Sum.inr a := fun h => hz (by rw [← h, Equiv.apply_symm_apply])
              simp [Pi.single_apply, hz, this]]
      rw [dirDeriv0_map]
      congr 1; unfold dirDeriv0; rw [Finset.sum_eq_single (eqv (Sum.inr a))]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hJ0K : IsUnit J0K.det := by
      rw [hJ0K_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hJ0F_det.map eF
    let P : MvPolynomial (Fin r' ⊕ Fin s) Ev := rename eqv.symm (MvPolynomial.map inc (ΦB q))
    have hP_zero : ∀ u : Fin r' → K, ∀ M : ℕ, max M0 C1 ≤ M →
        (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
        eval (Sum.elim (fun t => ι (u t)) (fun a => ι (vStar u a))) P = 0 := fun u M hM hu => by
      obtain ⟨h12, h21, hS_u⟩ := hxOf_S u M (le_trans (le_max_left _ _) hM) hu
      let wK : Fin m ⊕ Fin m → K := fun z => Sum.elim u (vStar u) (eqv.symm z)
      let A1 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inl k)) • (e k).map inc
      let A2 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inr k)) • (e k).map inc
      let xU : (Matrix (Fin n) (Fin n) Ev)ˣ := ⟨A1, A2, h12, h21⟩
      have h0 := eval_eq_zero_of_van_G S G hS inc q hq xU hS_u
      have heq : eval (Sum.elim (fun t => ι (u t)) (fun a => ι (vStar u a))) P =
          eval₂ inc (ICCDL.cdMat A1 A2) q := by
        dsimp [P]; rw [eval_rename, eval_map]
        let gEv : Fin m ⊕ Fin m → Ev := fun z => Sum.elim (fun t => ι (u t)) (fun a => ι (vStar u a)) (eqv.symm z)
        change eval₂ inc gEv (eval₂ (C.comp (RingHom.id B)) φB q) = _
        rw [eval₂_eval₂]
        have hφ : (fun z : Z => eval₂ inc gEv (φB z)) = ICCDL.cdMat A1 A2 := funext fun ⟨bl, i1, i2⟩ => by
          have hgEv_eq : ∀ z, gEv z = ι (wK z) := fun z => by
            dsimp [gEv, wK]; cases eqv.symm z <;> rfl
          cases bl
          · change eval₂ inc gEv (C ((1 : Matrix (Fin n) (Fin n) B) i1 i2) + ∑ k, C (e k i1 i2) * X (Sum.inr k)) =
              (1 + ∑ k, ι (wK (Sum.inr k)) • (e k).map inc) i1 i2
            rw [eval₂_add, eval₂_C, eval₂_sum, Matrix.add_apply, Matrix.sum_apply]
            congr 1
            · by_cases hij : i1 = i2 <;> simp [Matrix.one_apply, hij]
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [eval₂_mul, eval₂_C, eval₂_X, hgEv_eq, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, mul_comm]
          · change eval₂ inc gEv (C ((1 : Matrix (Fin n) (Fin n) B) i1 i2) + ∑ k, C (e k i1 i2) * X (Sum.inl k)) =
              (1 + ∑ k, ι (wK (Sum.inl k)) • (e k).map inc) i1 i2
            rw [eval₂_add, eval₂_C, eval₂_sum, Matrix.add_apply, Matrix.sum_apply]
            congr 1
            · by_cases hij : i1 = i2 <;> simp [Matrix.one_apply, hij]
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [eval₂_mul, eval₂_C, eval₂_X, hgEv_eq, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, mul_comm]
        rw [show inc.comp (RingHom.id B) = inc from rfl, hφ]
      rwa [heq]
    have hmem_P := V4LRU.LocalVanish.vanishing_nhd_mem_span_f_add_sq ι hγ_pos hγ_lt1 hι_bd harch
      π hπ_v hπ_ι fK fE hfK_map hfK0 J0K (fun _ _ => rfl) hJ0K vStar M0 C1 hvStar_approx P hP_zero
    -- Take dirDeriv0 along c := (inc ∘ algebraMap F B ∘ cCol j ∘ eqv)
    let cE : Fin r' ⊕ Fin s → Ev := fun t => inc (algebraMap F B (cCol j (eqv t)))
    have hkill_I : ∀ r ∈ Ideal.span (Set.range fE) +
        (Ideal.span (Set.range (X : Fin r' ⊕ Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev))) ^ 2,
        dirDeriv0 cE r = 0 := fun r hr => by
      obtain ⟨r1, hr1, r2, hr2, rfl⟩ := Submodule.mem_sup.mp hr
      rw [dirDeriv0_add]
      have h1 : dirDeriv0 cE r1 = 0 := Submodule.span_induction (by
        rintro _ ⟨k, rfl⟩
        dsimp [fE]; rw [dirDeriv0_rename]
        have : cE ∘ eqv.symm = (inc.comp (algebraMap F B)) ∘ cCol j := funext fun z => by simp [cE]
        rw [this, dirDeriv0_map, hcCol_f j k, map_zero])
        (by simp [dirDeriv0]) (fun _ _ _ _ ha hb => by rw [dirDeriv0_add, ha, hb, add_zero])
        (fun a b hb ha => by
          rw [smul_eq_mul, dirDeriv0_mul, ha, mul_zero, zero_add]
          have hb0 : eval 0 b = 0 := Submodule.span_induction (by
            rintro _ ⟨k, rfl⟩; rw [← hfK_map k, eval_zero_map, hfK0 k, map_zero])
            (map_zero _) (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
            (fun x _ _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hb
          rw [hb0, mul_zero]) hr1
      have h2 : dirDeriv0 cE r2 = 0 := dirDeriv0_mem_sq_X cE hr2
      rw [h1, h2, add_zero]
    have hd0 := hkill_I P hmem_P
    dsimp [P] at hd0
    rw [dirDeriv0_rename] at hd0
    have hce_eq : cE ∘ eqv.symm = inc ∘ (algebraMap F B ∘ cCol j) := funext fun z => by simp [cE]
    rw [hce_eq, dirDeriv0_map] at hd0
    have hdB : dirDeriv0 (algebraMap F B ∘ cCol j) (ΦB q) = 0 := inc.injective (hd0.trans (map_zero _).symm)
    -- Chain rule: dirDeriv0 (cCol j) (ΦB q) = coeff1 (1, 1) (v j, -v j) q
    exact (hchain_eq e (algebraMap F B ∘ cCol j) (fun k => by simp [hcCol_neg j k]) q).trans hdB
  -- Step 6: A ∈ lieG G → A ∈ span_B v
  have hv_span : ∀ A ∈ V4LRU.AdDet.lieG G, A ∈ Submodule.span B (Set.range v) := fun A hA => by
    -- First show A ∈ span_B e
    have hA_e : A ∈ Submodule.span B (Set.range e) :=
      lieG_mem_span_e S G hS b hb_span_all L e Cmat he_eq hA
    -- Write A = ∑ k, aB k • e k and deduce (aB, -aB) ∈ ker JF, hence A = ∑ j, aB (eqv (Sum.inl j)) • v j
    let aB : Fin m → B := fun k => ∑ i, ∑ j, (coeffE_L k i j).val * A i j
    have hA_eq : A = ∑ k : Fin m, aB k • e k := by
      have hcoeff_sum : ∀ (c : Fin m → B) (k : Fin m),
          ∑ i, ∑ j, (coeffE_L k i j).val * (∑ l, c l • e l) i j = c k := fun c k => by
        calc ∑ i, ∑ j, (coeffE_L k i j).val * (∑ l, c l • e l) i j
            = ∑ l, c l * ∑ i, ∑ j, (coeffE_L k i j).val * e l i j := by
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              trans ∑ i, ∑ l, ∑ j, (coeffE_L k i j).val * (c l * e l i j)
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
          _ = c k := by simp_rw [hdual_e]; simp
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hA_e
      have hc' : A = ∑ l : Fin m, c l • e l := by
        rw [← hc]; exact Finsupp.sum_fintype c (fun i a => a • e i) (fun _ => zero_smul _ _)
      have haB_eq : aB = c := funext fun k => by dsimp [aB]; rw [hc', hcoeff_sum]
      rwa [haB_eq]
    let dB : Fin m ⊕ Fin m → B := fun w => match w with | Sum.inl k => aB k | Sum.inr k => -aB k
    have hdB_f : ∀ k, dirDeriv0 dB (MvPolynomial.map (algebraMap F B) (f k)) = 0 := fun k => by
      let qk : MvPolynomial Z B := eval₂ C ΨB (MvPolynomial.map (algebraMap F B) (f k))
      have hqk_van : ∀ x ∈ G, eval (ICCDL.cdMat x.val x.inv) qk = 0 :=
        (hJ0_eq_vn qk).mp (hQ_to_J0 _ (Ideal.mem_map_of_mem _ (hf_mem k)))
      have hd := hA qk hqk_van
      have hψ_val : ∀ x : Fin m ⊕ Fin m,
          (eval₂ Polynomial.C (fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
            Polynomial.X * Polynomial.C (ICCDL.cdMat A (-A) z)) (ΨB x)).coeff 1 = dB x := fun x => by
        have h := hchain_eq e dB (fun _ => rfl) (ΨB x)
        have hAe : (∑ l : Fin m, dB (Sum.inl l) • e l) = A := hA_eq.symm
        change (eval₂ Polynomial.C (fun z => Polynomial.C (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z) +
          Polynomial.X * Polynomial.C (ICCDL.cdMat (∑ l, dB (Sum.inl l) • e l) (-(∑ l, dB (Sum.inl l) • e l)) z)) (ΨB x)).coeff 1 =
          dirDeriv0 dB (ΦB (ΨB x)) at h
        rw [hAe, hΦΨ x, dirDeriv0_X] at h
        exact h
      exact ((coeff1_comp_psi A dB ΨB hΨ_ev1 hψ_val (MvPolynomial.map (algebraMap F B) (f k))).2).symm.trans hd
    have hdB_eq : ∀ z : Fin m ⊕ Fin m, dB z = ∑ j : Fin r', dB (eqv (Sum.inl j)) * algebraMap F B (cCol j z) :=
      ker_eq_zero_of_pivot f eqv J0F (fun _ _ => rfl) hJ0F_det cCol hcCol_f
        (fun i j => by simp [cCol]) dB hdB_f
    have hA_eq_v : A = ∑ j : Fin r', dB (eqv (Sum.inl j)) • v j := by
      rw [hA_eq]; simp only [v, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]; congr 1
      exact hdB_eq (Sum.inl k)
    rw [hA_eq_v]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Step 7: Adjoint equivariance and det Mg = 1
  refine ⟨cCol, coeffE_L, ℓ,
    fun j i => by simp [cCol],
    fun j a => by dsimp only [cCol]; rw [Equiv.symm_apply_apply],
    hcCol_neg, hdual_e, hdual, hℓ_eq,
    hv_mem, hv_li, hv_span, fun g hg => ?_⟩
  exact ⟨V4LRU.LocalVanish.ad_det_eq_one_local w D S G hS hmd inc v hv_mem hv_li hv_span ℓ hdual g hg,
    fun j => ad_equiv_of_basis S G hS inc v hv_mem hv_span ℓ hdual g hg j⟩

end
end V4LRU.LocalLie
