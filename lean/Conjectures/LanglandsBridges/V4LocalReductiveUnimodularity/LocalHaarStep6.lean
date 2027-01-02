import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalLie
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalHaarConj

/-!
Step 6 helper for `LocalHaar.lean`: combines `LocalLie.lieG_basis_and_ad_det` with
`LocalHaarConj.desc_ad_matrix` to produce `MgK ∈ GL_{r'}(K)` with `det MgK = 1`.
-/

namespace V4LRU.LocalHaarStep6
noncomputable section

open MvPolynomial
open scoped BigOperators Classical

private lemma inv_eq_of_eq {s : ℕ} {F : Type} [Field F]
    {A B : Matrix (Fin s) (Fin s) F}
    (hAB : A = B)
    (invA invB : Matrix (Fin s) (Fin s) F)
    (hinvA : A * invA = 1) (hinvB : invB * B = 1) :
    invA = invB := by
  subst hAB
  calc invA = (invB * A) * invA := by rw [hinvB, Matrix.one_mul]
    _ = invB * (A * invA) := Matrix.mul_assoc _ _ _
    _ = invB := by rw [hinvA, Matrix.mul_one]

lemma desc_ad_step6 {p n r m r' dFull : ℕ} [Fact p.Prime]
    {F K Ev V0G : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    [Field K] [Valued K (WithZero (Multiplicative ℤ))] [CompleteSpace K]
    [Field Ev] [CharP Ev p]
    [LinearOrderedCommGroupWithZero V0G] [Valued Ev V0G]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom (AlgebraicClosure F)) (ICCDL.cdMat g.val g.inv) q = 0)
    (hmd : V4LRU.RootData.Model (AlgebraicClosure F) G w D)
    (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (ICCDL.cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_li_L : LinearIndependent L (fun k i j => (⟨e k i j, he_L k i j⟩ : L)))
    (he_fix : ∀ k (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (Matrix.of fun i j => g (e k (σ g⁻¹ i) (σ g⁻¹ j))) = e k)
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F)))
    (eFull : Fin dFull → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (A_mat P_mat : Matrix (Fin m) (Fin dFull) F)
    (he_to_full : ∀ k, e k = ∑ l, algebraMap F (AlgebraicClosure F) (A_mat k l) • eFull l)
    (inc : AlgebraicClosure F →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ a, ι (eF a) = inc (algebraMap F (AlgebraicClosure F) a))
    (γ : V0G) (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x k, Valued.v x ≤ WithZero.exp k → Valued.v (ι x) ≤ γ ^ (-k))
    (harch : ∀ x : Ev, x ≠ 0 → ∃ k : ℕ, γ ^ k < Valued.v x ∧ Valued.v x < γ ^ (-(k : ℤ)))
    (π : Kˣ) (hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ)) (hπ_ι : Valued.v (ι π.val) = γ)
    (lc : Set (Matrix (Fin n) (Fin n) Ev))
    (hlc_eq : lc = closure {a | ∃ y : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
      ((∀ i j, IsSeparable F (y i j)) ∧
        ∀ g0 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ i j,
          y (σ g0 i) (σ g0 j) = g0 (y i j)) ∧
      ∀ i j, a i j = inc (y i j)})
    (hlc_iff : ∀ M, M ∈ lc ↔ ∃ c : Fin dFull → K, M = ∑ l, ι (c l) • (eFull l).map inc)
    (hproj_e_Ev : ∀ (c : Fin dFull → K) (M : Matrix (Fin n) (Fin n) Ev),
      (∃ d : Fin m → Ev, M = ∑ k, d k • (e k).map inc) →
      M = ∑ l, ι (c l) • (eFull l).map inc →
      ∃ d : Fin m → K, M = ∑ k, ι (d k) • (e k).map inc ∧
        ∀ k, d k = ∑ l, eF (P_mat k l) * c l)
    (J0 : Ideal (MvPolynomial (Bool × Fin n × Fin n) (ZMod p)))
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (f : Fin (m + m - r') → MvPolynomial (Fin m ⊕ Fin m) F)
    (Ggen : Finset (MvPolynomial (Fin m ⊕ Fin m) F))
    (ΨB : Fin m ⊕ Fin m → MvPolynomial (Bool × Fin n × Fin n) (AlgebraicClosure F))
    (eqv : (Fin r' ⊕ Fin (m + m - r')) ≃ (Fin m ⊕ Fin m))
    (J0F : Matrix (Fin (m + m - r')) (Fin (m + m - r')) F)
    (hJ0F_def : ∀ b a, J0F b a = eval 0 (pderiv (eqv (Sum.inr a)) (f b)))
    (hJ0F_det : IsUnit J0F.det)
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
    (hQF_ev0 : ∀ h ∈ Q_F, eval 0 h = 0)
    (hf_mem : ∀ b, f b ∈ Q_F)
    (hGgen : Q_F = Ideal.span (Ggen : Set (MvPolynomial (Fin m ⊕ Fin m) F)))
    (hGgen_clear : ∀ h ∈ Ggen,
      ∃ δ : MvPolynomial (Fin m ⊕ Fin m) (AlgebraicClosure F),
        eval 0 δ ≠ 0 ∧
        δ * MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h ∈
          Ideal.span (Set.range fun k => MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (f k)))
    (hΦΨ : ∀ z : Fin m ⊕ Fin m,
      eval₂Hom C (fun w : Bool × Fin n × Fin n =>
        if w.1 then C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) w.2.1 w.2.2) +
            ∑ k : Fin m, C (e k w.2.1 w.2.2) * X (Sum.inl k)
        else C ((1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) w.2.1 w.2.2) +
            ∑ k : Fin m, C (e k w.2.1 w.2.2) * X (Sum.inr k)) (ΨB z) = X z)
    (hQ_to_J0 : ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))),
      eval₂ C ΨB h ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))))
    (hΨ_ev1 : ∀ z, eval (ICCDL.cdMat (1 : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) 1) (ΨB z) = 0)
    (vStar : (Fin r' → K) → Fin (m + m - r') → K)
    (M0 C_lin : ℕ)
    (hlin_approx : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let fK := fun k => rename eqv.symm (MvPolynomial.map eF (f k))
      let J0K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
      let v1 := fun a => eval u (-∑ b, C (J0K⁻¹ a b) * bind₁ (Sum.elim X 0) (fK b))
      ∀ a, Valued.v (vStar u a - v1 a) ≤ WithZero.exp (-((M : ℤ) * 2 - C_lin)))
    (hxOf_S : ∀ u : Fin r' → K, ∀ M : ℕ, M0 ≤ M →
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M : ℤ))) →
      let wK := fun z : Fin m ⊕ Fin m => Sum.elim u (vStar u) (eqv.symm z)
      let A1 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inl k)) • (e k).map inc
      let A2 : Matrix (Fin n) (Fin n) Ev := 1 + ∑ k : Fin m, ι (wK (Sum.inr k)) • (e k).map inc
      A1 * A2 = 1 ∧ A2 * A1 = 1 ∧
        ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat A1 A2) q = 0)
    (g : (Matrix (Fin n) (Fin n) Ev)ˣ)
    (hgS : ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat g.val g.inv) q = 0)
    (hgSi : ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (ICCDL.cdMat g.inv g.val) q = 0)
    (hglc : g.val ∈ lc) (hglci : g.inv ∈ lc) :
    ∃ cCol : Fin r' → Fin m ⊕ Fin m → F,
      (∀ j i, cCol j (eqv (Sum.inl i)) = if i = j then 1 else 0) ∧
      (∀ j a, cCol j (eqv (Sum.inr a)) = -∑ b : Fin (m + m - r'), J0F⁻¹ a b * eval 0 (pderiv (eqv (Sum.inl j)) (f b))) ∧
      (∀ j k, cCol j (Sum.inr k) = -cCol j (Sum.inl k)) ∧
      ∃ MgK : (Matrix (Fin r') (Fin r') K)ˣ,
        MgK.val.det = 1 ∧
        (∀ j, g.val * (∑ k, algebraMap F (AlgebraicClosure F) (cCol j (Sum.inl k)) • e k).map inc * g.inv =
          ∑ i, ι (MgK.val i j) • (∑ k, algebraMap F (AlgebraicClosure F) (cCol i (Sum.inl k)) • e k).map inc) ∧
        (∀ j, g.inv * (∑ k, algebraMap F (AlgebraicClosure F) (cCol j (Sum.inl k)) • e k).map inc * g.val =
          ∑ i, ι (MgK.inv i j) • (∑ k, algebraMap F (AlgebraicClosure F) (cCol i (Sum.inl k)) • e k).map inc) := by
  classical
  have hJ0_eq : (Matrix.of fun k j => eval 0 (pderiv (eqv (Sum.inr j)) (f k))) = J0F :=
    Matrix.ext fun b a => (hJ0F_def b a).symm
  have hJ0F_det' : IsUnit (Matrix.of fun k j => eval 0 (pderiv (eqv (Sum.inr j)) (f k))).det := by
    rwa [hJ0_eq]
  obtain ⟨cCol, coeffE_L, ℓ, hcCol_inl, hcCol_inr, hcCol_neg, hdual_e, hdual, hℓ_eq, _, _, _, had⟩ :=
    V4LRU.LocalLie.lieG_basis_and_ad_det S w D G hS hmd b hb_span_all
      L e he_L he_li_L Cmat he_eq J0 Q_F f Ggen ΨB eqv hJ0F_det' hJ0_eq_vn hmat_in hQF_ev0 hf_mem
      hGgen hGgen_clear hΦΨ hQ_to_J0 hΨ_ev1 inc ι eF hι_eF hγ_pos hγ_lt1 hι_bd harch π hπ_v hπ_ι
      vStar M0 C_lin (fun u M hM hu => hlin_approx u M (le_trans (le_max_left _ _) hM) hu) hxOf_S
  have hMinv : (Matrix.of fun k j => eval 0 (pderiv (eqv (Sum.inr j)) (f k)))⁻¹ = J0F⁻¹ :=
    inv_eq_of_eq hJ0_eq _ _
      (Matrix.mul_nonsing_inv _ hJ0F_det') (Matrix.nonsing_inv_mul _ hJ0F_det)
  have hcCol_inr' : ∀ j a, cCol j (eqv (Sum.inr a)) =
      -∑ b : Fin (m + m - r'), J0F⁻¹ a b * eval 0 (pderiv (eqv (Sum.inl j)) (f b)) := fun j a => by
    rw [hcCol_inr j a, hMinv]
  let Mg : Matrix (Fin r') (Fin r') Ev := Matrix.of fun i j =>
    ∑ a, ∑ b, ∑ c, ∑ d, inc (ℓ i (Matrix.single a b 1) * (∑ k, algebraMap F (AlgebraicClosure F) (cCol j (Sum.inl k)) • e k) c d) *
      g.val a c * g.inv d b
  let MgInv : Matrix (Fin r') (Fin r') Ev := Matrix.of fun i j =>
    ∑ a, ∑ b, ∑ c, ∑ d, inc (ℓ i (Matrix.single a b 1) * (∑ k, algebraMap F (AlgebraicClosure F) (cCol j (Sum.inl k)) • e k) c d) *
      g.inv a c * g.val d b
  obtain ⟨hMg_det, hMg_eq'⟩ := had g hgS
  obtain ⟨_, hMgInv_eq'⟩ := had g⁻¹ hgSi
  obtain ⟨MgK, hMgK_val, hMgK_inv, hdet⟩ :=
    V4LRU.LocalHaarConj.desc_ad_matrix L σ inc ι eF hι_eF e he_L he_fix eFull A_mat P_mat
      he_to_full hproj_e_Ev (fun M hM => (hlc_iff M).mp (hlc_eq ▸ hM)) eqv cCol hcCol_neg coeffE_L hdual_e
      ℓ hℓ_eq hdual g (hlc_eq ▸ hglc) (hlc_eq ▸ hglci)
      Mg MgInv hMg_det hMg_eq' hMgInv_eq'
  have hdet_eq : MgK.val.det = 1 := ι.injective (by
    rw [map_one, RingHom.map_det ι MgK.val]
    have hmap : ι.mapMatrix MgK.val = Mg := hMgK_val
    rw [hmap]; exact hMg_det)
  exact ⟨cCol, hcCol_inl, hcCol_inr', hcCol_neg, MgK, hdet_eq,
    fun j => by
      rw [hMg_eq' j]
      refine Finset.sum_congr rfl fun i _ => ?_
      change Mg i j • _ = ι (MgK.val i j) • _
      exact congrArg (· • _) (congrFun (congrFun hMgK_val i) j).symm,
    fun j => by
      have hj := hMgInv_eq' j
      change g.inv * (∑ k, algebraMap F (AlgebraicClosure F) (cCol j (Sum.inl k)) • e k).map inc * g.val =
        ∑ i, MgInv i j • (∑ k, algebraMap F (AlgebraicClosure F) (cCol i (Sum.inl k)) • e k).map inc at hj
      rw [hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (· • _) (congrFun (congrFun hMgK_inv i) j).symm⟩

end
end V4LRU.LocalHaarStep6
