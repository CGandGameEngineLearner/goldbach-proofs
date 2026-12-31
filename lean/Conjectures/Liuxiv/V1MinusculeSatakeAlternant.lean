import Mathlib

theorem Msa.er {M : Type} [CommMonoid M] {n : ℕ} (f : Fin (n+1) → M) (p : Fin (n+1)) :
    ∏ j ∈ Finset.univ.erase p, f j = ∏ j : Fin n, f (Equiv.swap 0 p j.succ) := by
  symm
  refine Finset.prod_bij (fun j _ => Equiv.swap 0 p j.succ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
    have h1 := congrArg (Equiv.swap 0 p) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
    exact Fin.succ_ne_zero _ h1
  · intro a _ b _ h
    exact Fin.succ_injective _ ((Equiv.swap 0 p).injective h)
  · intro b hb
    have h1 : Equiv.swap 0 p b ≠ 0 := by
      intro h
      apply (Finset.mem_erase.1 hb).1
      have := congrArg (Equiv.swap 0 p) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h1
    exact ⟨j, Finset.mem_univ _, by rw [hj, Equiv.swap_apply_self]⟩

theorem Msa.lag {L : Type} [Field L] {n : ℕ} (x : Fin n → L) (hx : Function.Injective x) (t : L) :
    ∏ j, (Polynomial.X + Polynomial.C (x j)) - ∏ j, (Polynomial.X + Polynomial.C (t * x j)) =
    ∑ k, Polynomial.C ((1-t) * x k * ∏ j ∈ Finset.univ.erase k, (x k - t * x j) / (x k - x j)) *
      ∏ j ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (x j)) := by
  have hdeg : ∀ (s : Finset (Fin n)) (y : Fin n → L),
      (∏ j ∈ s, (Polynomial.X + Polynomial.C (y j))).degree = ((s.card : ℕ) : WithBot ℕ) := by
    intro s y
    rw [Polynomial.degree_prod]
    simp [Polynomial.degree_X_add_C]
  have hmon : ∀ (y : Fin n → L), (∏ j, (Polynomial.X + Polynomial.C (y j))).Monic := fun y =>
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ) (v := fun k => -x k)
    (fun a _ b _ h => hx (neg_injective h)) ?_ ?_ ?_
  · rw [← hdeg Finset.univ x]
    exact Polynomial.degree_sub_lt ((hdeg _ _).trans (hdeg _ _).symm) (hmon x).ne_zero
      ((hmon x).leadingCoeff.trans (hmon fun j => t * x j).leadingCoeff.symm)
  · rw [← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← Polynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (Polynomial.mem_degreeLT.2 ?_)
    rw [hdeg]
    exact_mod_cast Finset.card_erase_lt_of_mem (Finset.mem_univ k)
  · intro k _
    rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Finset.sum_eq_single k]
    · simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X]
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by ring), mul_assoc, ← Finset.prod_mul_distrib,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have : ∏ j ∈ Finset.univ.erase k, (x k - t * x j) / (x k - x j) * (-x k + x j) =
          ∏ j ∈ Finset.univ.erase k, (-x k + t * x j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have : x k - x j ≠ 0 := sub_ne_zero.2 fun h => (Finset.mem_erase.1 hj).1 (hx h).symm
        field_simp
        ring
      rw [this]
      ring
    · intro i _ hik
      simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X]
      have h0 : ∏ j ∈ Finset.univ.erase i, (-x k + x j) = 0 := Finset.prod_eq_zero
        (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩) (by ring)
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h

theorem Msa.esy {L : Type} [Field L] {n : ℕ} (x : Fin (n+1) → L) (hx : Function.Injective x) (t : L)
    (r : ℕ) (hr : r ≤ n) :
    (1 - t^(r+1)) * ∑ S ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard (r+1), ∏ i ∈ S, x i =
    ∑ k, (1-t) * x k * (∏ j : Fin n, (x k - t * x (Equiv.swap 0 k j.succ)) /
      (x k - x (Equiv.swap 0 k j.succ))) *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, x (Equiv.swap 0 k i.succ) := by
  have h := congrArg (fun p : Polynomial L => p.coeff (n - r)) (Msa.lag x hx t)
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at h
  have c1 : n + 1 - (n - r) = r + 1 := by omega
  have c2 : n - (n - r) = r := by omega
  rw [Finset.prod_X_add_C_coeff _ _ (by simp; omega), Finset.prod_X_add_C_coeff _ _ (by simp; omega)] at h
  simp only [Finset.card_univ, Fintype.card_fin, c1] at h
  have h2 : ∑ S ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard (r+1), ∏ i ∈ S, (t * x i) =
      t^(r+1) * ∑ S ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard (r+1), ∏ i ∈ S, x i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hS).2]
  rw [h2] at h
  rw [sub_mul, one_mul, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Msa.er, Msa.er, Finset.prod_X_add_C_coeff _ _ (by simp)]
  simp only [Finset.card_univ, Fintype.card_fin, c2]

theorem Msa.van {L : Type} [Field L] {n : ℕ} (x : Fin n → L) (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ).val : L) * (∏ i, ∏ j ∈ Finset.Ioi i, (x (σ i) - 1 * x (σ j))) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (x i - 1 * x j) := by
  have h : ∀ y : Fin n → L, ∏ i, ∏ j ∈ Finset.Ioi i, (y i - 1 * y j) =
      (Matrix.vandermonde fun i => -y i).det := by
    intro y
    rw [Matrix.det_vandermonde]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rw [h x, h fun i => x (σ i)]
  have h1 : (Matrix.vandermonde fun i => -x (σ i)) =
      (Matrix.vandermonde fun i => -x i).submatrix σ id := rfl
  rw [h1, Matrix.det_permute, ← mul_assoc]
  have : (((Equiv.Perm.sign σ).val : ℤ) : L) * (((Equiv.Perm.sign σ).val : ℤ) : L) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [this, one_mul]

theorem Msa.fld {L : Type} [Field L] (t : L) (ht : 1 - t ≠ 0) : ∀ (n : ℕ) (x : Fin n → L),
    Function.Injective x → (∀ i, x i ≠ 0) → ∀ r ≤ n,
    (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ).val : L) * (∏ i : Fin n with i.val < r, x (σ i)) * (∏ i, ∏ j ∈ Finset.Ioi i, ((x ∘ σ) i - t * (x ∘ σ) j))) =
      ((∏ i ∈ Finset.range r, ∑ j ∈ Finset.range (i+1), t ^ j) * (∏ i ∈ Finset.range (n-r), ∑ j ∈ Finset.range (i+1), t ^ j) * (∏ i, ∏ j ∈ Finset.Ioi i, (x i - 1 * x j)) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, x i) := by
  intro n
  induction n with
  | zero =>
    intro x _ _ r hr
    obtain rfl : r = 0 := by omega
    simp
  | succ n ih =>
    intro x hx hx0
    have step : ∀ r ≤ n, (∑ σ : Equiv.Perm (Fin (n+1)), ((Equiv.Perm.sign σ).val : L) * (∏ i : Fin (n+1) with i.val < (r+1), x (σ i)) * (∏ i, ∏ j ∈ Finset.Ioi i, ((x ∘ σ) i - t * (x ∘ σ) j))) =
      ((∏ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (i+1), t ^ j) * (∏ i ∈ Finset.range ((n+1)-(r+1)), ∑ j ∈ Finset.range (i+1), t ^ j) * (∏ i, ∏ j ∈ Finset.Ioi i, (x i - 1 * x j)) * ∑ S ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard (r+1), ∏ i ∈ S, x i) := by
      intro r hr
      have hgeo : (∑ j ∈ Finset.range (r+1), t^j) * (1 - t) = 1 - t^(r+1) := by
        have := geom_sum_mul_neg t (r+1)
        exact this
      have hsub : n + 1 - (r + 1) = n - r := by omega
      rw [hsub, Finset.prod_range_succ]
      have hinner : ∀ p : Fin (n+1), ∑ e : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p, e))).val : L) *
          (∏ i : Fin (n+1) with i.val < r+1, x (Equiv.Perm.decomposeFin.symm (p, e) i)) *
          (∏ i, ∏ j ∈ Finset.Ioi i, ((x ∘ Equiv.Perm.decomposeFin.symm (p, e)) i -
            t * (x ∘ Equiv.Perm.decomposeFin.symm (p, e)) j)) =
          (∏ i ∈ Finset.range r, ∑ j ∈ Finset.range (i+1), t ^ j) * (∏ i ∈ Finset.range (n-r), ∑ j ∈ Finset.range (i+1), t ^ j) * (∏ i, ∏ j ∈ Finset.Ioi i, (x i - 1 * x j)) *
            (x p * (∏ j : Fin n, (x p - t * x (Equiv.swap 0 p j.succ)) /
              (x p - x (Equiv.swap 0 p j.succ))) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, x (Equiv.swap 0 p i.succ)) := by
        intro p
        let y : Fin n → L := fun j => x (Equiv.swap 0 p j.succ)
        have hy : Function.Injective y := fun a b h =>
          Fin.succ_injective _ ((Equiv.swap 0 p).injective (hx h))
        have IH := ih y hy (fun _ => hx0 _) r hr
        have hv := Msa.van x (Equiv.swap 0 p)
        rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero] at hv
        simp only [Fin.prod_Ioi_succ, Equiv.swap_apply_left] at hv
        have hne : ∀ j : Fin n, x p - x (Equiv.swap 0 p j.succ) ≠ 0 := by
          intro j
          refine sub_ne_zero.2 fun h => ?_
          have h1 := hx h
          have h2 := congrArg (Equiv.swap 0 p) h1
          rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
          exact Fin.succ_ne_zero _ h2.symm
        have hq : (∏ j : Fin n, (x p - 1 * x (Equiv.swap 0 p j.succ))) *
            (∏ j : Fin n, (x p - t * x (Equiv.swap 0 p j.succ)) /
              (x p - x (Equiv.swap 0 p j.succ))) =
            ∏ j : Fin n, (x p - t * x (Equiv.swap 0 p j.succ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [one_mul, mul_div_cancel₀ _ (hne j)]
        have hsg : ∀ e : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p, e))).val : L) =
            ((Equiv.Perm.sign (Equiv.swap 0 p)).val : L) * ((Equiv.Perm.sign e).val : L) := by
          intro e
          rw [Equiv.Perm.decomposeFin.symm_sign]
          by_cases hp : p = 0
          · subst hp; simp
          · rw [Equiv.Perm.sign_swap (Ne.symm hp)]; simp [hp]
        have hterm : ∀ e : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p, e))).val : L) *
          (∏ i : Fin (n+1) with i.val < r+1, x (Equiv.Perm.decomposeFin.symm (p, e) i)) *
          (∏ i, ∏ j ∈ Finset.Ioi i, ((x ∘ Equiv.Perm.decomposeFin.symm (p, e)) i -
            t * (x ∘ Equiv.Perm.decomposeFin.symm (p, e)) j)) =
          ((Equiv.Perm.sign (Equiv.swap 0 p)).val : L) * x p *
            (∏ j : Fin n, (x p - t * x (Equiv.swap 0 p j.succ))) *
          (((Equiv.Perm.sign e).val : L) * (∏ i : Fin n with i.val < r, y (e i)) *
            (∏ i, ∏ j ∈ Finset.Ioi i, ((y ∘ e) i - t * (y ∘ e) j))) := by
          intro e
          rw [hsg, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ, Fin.prod_univ_succ,
            Fin.prod_Ioi_zero]
          simp only [Fin.prod_Ioi_succ, Function.comp, Equiv.Perm.decomposeFin_symm_apply_zero,
            Equiv.Perm.decomposeFin_symm_apply_succ, Fin.val_zero, Fin.val_succ,
            Nat.succ_lt_succ_iff, Nat.succ_pos, if_true, y]
          rw [Equiv.prod_comp e (fun j => x p - t * x (Equiv.swap 0 p j.succ))]
          ring
        rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.mul_sum, IH, ← hv, ← hq]
        ring
      rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type,
        Finset.sum_congr rfl fun p _ => hinner p, ← Finset.mul_sum]
      have hE := Msa.esy x hx t r hr
      apply mul_left_cancel₀ ht
      have hE' : (1-t) * ∑ p, (x p * (∏ j : Fin n, (x p - t * x (Equiv.swap 0 p j.succ)) /
              (x p - x (Equiv.swap 0 p j.succ))) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, x (Equiv.swap 0 p i.succ)) =
          (1 - t^(r+1)) * ∑ S ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard (r+1), ∏ i ∈ S, x i := by
        rw [hE, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [mul_left_comm, hE', ← hgeo]
      ring
    intro r hr
    cases r with
    | succ r => exact step r (by omega)
    | zero =>
      have h := step n le_rfl
      have hX : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
      apply mul_left_cancel₀ hX
      have e1 : ∀ σ : Equiv.Perm (Fin (n+1)),
          (∏ i : Fin (n+1) with i.val < n+1, x (σ i)) = ∏ i, x i := by
        intro σ
        rw [Finset.filter_true_of_mem fun i _ => i.2]
        exact Equiv.prod_comp σ x
      have e2 : ∑ S ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard (n+1), ∏ i ∈ S, x i = ∏ i, x i := by
        have : (Finset.univ : Finset (Fin (n+1))).powersetCard (n+1) = {Finset.univ} := by
          have := Finset.powersetCard_self (Finset.univ : Finset (Fin (n+1)))
          rwa [Finset.card_univ, Fintype.card_fin] at this
        rw [this, Finset.sum_singleton]
      simp only [e1, e2, Nat.sub_self, Finset.range_zero, Finset.prod_empty, mul_one, one_mul] at h
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty, mul_one, Finset.range_zero,
        one_mul, Nat.sub_zero, Finset.powersetCard_zero, Finset.sum_singleton]
      rw [mul_comm (∏ i, x i) (_ * _), ← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring

theorem Msa.tr {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (n r : ℕ) (x : Fin n → A) (t : A) :
    φ (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ).val : A) * (∏ i : Fin n with i.val < r, x (σ i)) * (∏ i, ∏ j ∈ Finset.Ioi i, ((x ∘ σ) i - t * (x ∘ σ) j))) = (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ).val : B) * (∏ i : Fin n with i.val < r, (fun i => φ (x i)) (σ i)) * (∏ i, ∏ j ∈ Finset.Ioi i, (((fun i => φ (x i)) ∘ σ) i - (φ t) * ((fun i => φ (x i)) ∘ σ) j))) ∧
    φ ((∏ i ∈ Finset.range r, ∑ j ∈ Finset.range (i+1), t ^ j) * (∏ i ∈ Finset.range (n-r), ∑ j ∈ Finset.range (i+1), t ^ j) * (∏ i, ∏ j ∈ Finset.Ioi i, (x i - 1 * x j)) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, x i) = ((∏ i ∈ Finset.range r, ∑ j ∈ Finset.range (i+1), (φ t) ^ j) * (∏ i ∈ Finset.range (n-r), ∑ j ∈ Finset.range (i+1), (φ t) ^ j) * (∏ i, ∏ j ∈ Finset.Ioi i, ((fun i => φ (x i)) i - 1 * (fun i => φ (x i)) j)) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, (fun i => φ (x i)) i) := by
  constructor
  · simp only [map_sum, map_mul, map_prod, map_sub, map_intCast, Function.comp]
  · simp only [map_sum, map_mul, map_prod, map_sub, map_pow, map_one]


theorem Conjectures.Liuxiv.V1MinusculeSatakeAlternant : (∀ (R : Type) [CommRing R] (n r : ℕ), r ≤ n → ∀ (x : Fin n → R) (t : R),
  let fac := fun m : ℕ => ∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (i+1), t ^ j
  let alt := fun (y : Fin n → R) (u : R) =>
    ∏ i, ∏ j ∈ Finset.Ioi i, (y i - u * y j)
  (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ).val : R) *
    (∏ i : Fin n with i.val < r, x (σ i)) * alt (x ∘ σ) t) =
  fac r * fac (n-r) * alt x 1 *
    ∑ S ∈ Finset.univ.powersetCard r, ∏ i ∈ S, x i) := by
  classical
  intro R _ n r hr x t fac alt
  let A := MvPolynomial (Option (Fin n)) ℤ
  let F := FractionRing A
  let X : Fin n → A := fun i => MvPolynomial.X (some i)
  let s : A := MvPolynomial.X none
  have hi : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have hs : (1 : F) - algebraMap A F s ≠ 0 := by
    intro h
    have h1 : algebraMap A F 1 = algebraMap A F s := by rw [map_one]; exact sub_eq_zero.1 h
    have h2 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) (hi h1)
    simp [s] at h2
  have h1 := Msa.fld (algebraMap A F s) hs n (fun i => algebraMap A F (X i))
    (fun a b h => Option.some_injective _ (MvPolynomial.X_injective (hi h)))
    (fun i h => MvPolynomial.X_ne_zero (R := ℤ) (some i) (hi (h.trans (map_zero _).symm))) r hr
  have h2 := Msa.tr (algebraMap A F) n r X s
  have h3 := hi (h2.1.trans (h1.trans h2.2.symm))
  let ψ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun o => o.elim t x)
  have h4 := Msa.tr ψ n r X s
  have h5 := h4.1.symm.trans ((congrArg ψ h3).trans h4.2)
  have hX : (fun i => ψ (X i)) = x := by
    funext i
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hS : ψ s = t := MvPolynomial.eval₂Hom_X' _ _ _
  rw [hX, hS] at h5
  exact h5
