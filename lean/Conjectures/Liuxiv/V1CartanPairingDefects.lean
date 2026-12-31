import Mathlib

theorem Conjectures.Liuxiv.V1CartanPairingDefects : (∀ (p n m : ℕ) [Fact p.Prime] (U : Matrix (Fin n) (Fin m) ℤ)
  (V : Matrix (Fin m) (Fin n) ℤ),
  let u := U.map (Int.castRingHom (ZMod p))
  let v := V.map (Int.castRingHom (ZMod p))
  (p : ℤ) ^ ((n - u.rank) + (n - v.rank)) ∣ (U * V).det ∧
    ((p : ℤ) ∣ (U * V).det → ¬ (p : ℤ) ^ 2 ∣ (U * V).det →
      (u.rank = v.rank → (u * v).rank < v.rank ∧
        ∃ x : Fin n → ZMod p, v.mulVec x ≠ 0 ∧ u.mulVec (v.mulVec x) = 0))) := by
  classical
  intro p n m hp U V u v
  let f := Int.castRingHom (ZMod p)
  have nullity {r : ℕ} (M : Matrix (Fin r) (Fin n) (ZMod p)) :
      M.rank + Module.finrank (ZMod p) (LinearMap.ker M.mulVecLin) = n := by
    simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
      M.mulVecLin.finrank_range_add_finrank_ker
  have extract (B : Matrix (Fin m) (Fin n) ℤ) :
      ∃ (t : ℤ) (T : Matrix (Fin m) (Fin n) ℤ), IsCoprime (p : ℤ) t ∧
        ∀ A : Matrix (Fin n) (Fin m) ℤ, (A * B).det * t =
          (A * T).det * (p : ℤ) ^ (n - (B.map f).rank) := by
    let K := LinearMap.ker (B.map f).mulVecLin
    obtain ⟨W, hW⟩ := K.exists_isCompl
    let k := Module.finrank (ZMod p) K
    let w := Module.finrank (ZMod p) W
    let b := Module.finBasis (ZMod p) K
    let c := Module.finBasis (ZMod p) W
    let d := (b.prod c).map (K.prodEquivOfIsCompl W hW)
    have hc : Fintype.card (Fin k ⊕ Fin w) = n := by
      rw [← Module.finrank_eq_card_basis d, Module.finrank_pi, Fintype.card_fin]
    let e := (Fintype.equivFinOfCardEq hc).symm
    let P : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => ((d (e j) i).val : ℤ)
    have col (j : Fin n) : (P.map f).col j = d (e j) := by
      funext i
      change (((d (e j) i).val : ℤ) : ZMod p) = _
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have ht : IsCoprime (p : ℤ) P.det := by
      have prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)
      apply prime.coprime_iff_not_dvd.mpr
      intro h
      have hz : f P.det = 0 := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr h
      rw [f.map_det] at hz
      have hi : Function.Injective (P.map f).mulVec := by
        rw [Matrix.mulVec_injective_iff, show (P.map f).col = d ∘ e from funext col]
        exact d.linearIndependent.comp e e.injective
      exact ((P.map f).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero hz
    let g : Fin k ⊕ Fin w → ℤ := Sum.elim (fun _ => (p : ℤ)) (fun _ => 1)
    have hd (i : Fin m) (j : Fin n) : g (e j) ∣ (B * P) i j := by
      cases hj : e j with
      | inr l => exact one_dvd _
      | inl l =>
        change (p : ℤ) ∣ _
        apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
        change ((B * P).map f) i j = 0
        rw [Matrix.map_mul]
        change (B.map f).mulVec ((P.map f).col j) i = 0
        rw [col, hj]
        have he : d (Sum.inl l) = (b l : Fin n → ZMod p) := by
          simp [d]
        rw [he]
        exact congrFun (show (B.map f).mulVec (b l) = 0 from (b l).property) i
    choose a ha using hd
    let T : Matrix (Fin m) (Fin n) ℤ := Matrix.of a
    have hT : B * P = T * Matrix.diagonal (g ∘ e) := by
      ext i j
      rw [Matrix.mul_diagonal, mul_comm]
      exact ha i j
    refine ⟨P.det, T, ht, ?_⟩
    intro A
    rw [← Matrix.det_mul, Matrix.mul_assoc, hT, ← Matrix.mul_assoc, Matrix.det_mul,
      Matrix.det_diagonal, show (∏ j, (g ∘ e) j) = ∏ l, g l from e.prod_comp g,
      Fintype.prod_sum_type]
    have hk : n - (B.map f).rank = k := by
      have h : (B.map f).rank + k = n := nullity _
      omega
    simp [g, hk]
  have div : (p : ℤ) ^ ((n - u.rank) + (n - v.rank)) ∣ (U * V).det := by
    obtain ⟨t, T, ht, hT⟩ := extract V
    obtain ⟨s, S, hs, hS⟩ := extract U.transpose
    have h := hS T.transpose
    change (T.transpose * U.transpose).det * s =
      (T.transpose * S).det * (p : ℤ) ^ (n - u.transpose.rank) at h
    rw [← Matrix.transpose_mul, Matrix.det_transpose, Matrix.rank_transpose] at h
    apply (ht.mul_right hs).pow_left.dvd_of_dvd_mul_right
    rw [← mul_assoc, hT U, mul_right_comm _ _ s, h, pow_add]
    exact ⟨(T.transpose * S).det, by change _ * (p : ℤ) ^ (n - v.rank) = _; ring⟩
  refine ⟨div, ?_⟩
  intro hd h2 he
  have hv : v.rank = n := by
    by_contra h
    apply h2
    apply dvd_trans _ div
    apply pow_dvd_pow
    have := v.rank_le_width
    omega
  have inj : Function.Injective v.mulVec := by
    have h := nullity v
    have hz : Module.finrank (ZMod p) (LinearMap.ker v.mulVecLin) = 0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  have hz : (u * v).det = 0 := by
    change (U.map f * V.map f).det = 0
    rw [← Matrix.map_mul]
    exact (f.map_det (U * V)).symm.trans ((CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hd)
  have hn : LinearMap.ker (u * v).mulVecLin ≠ ⊥ := by
    intro h
    have hi : Function.Injective (u * v).mulVec := LinearMap.ker_eq_bot.mp h
    exact ((u * v).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero hz
  constructor
  · have h := nullity (u * v)
    have hpos := mt Submodule.finrank_eq_zero.mp hn
    omega
  · obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp hn
    refine ⟨x, fun h => hne (inj (h.trans (Matrix.mulVec_zero v).symm)), ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hx
