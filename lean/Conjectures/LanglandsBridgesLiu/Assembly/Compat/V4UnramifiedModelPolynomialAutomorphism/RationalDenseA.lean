-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.RationalDenseA.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 8a48b1c3ff32c7311ed40455b4a3547391f73bcf7632b227b58ab6dd0bd2e398.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.LocalBaseA

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing Filter Topology

/-- Helper: given a finite separable Galois extension `L / F` inside `K` (with finite Galois
group `H = L ≃ₐ[F] L`) and a permutation action `ρ : H →* Equiv.Perm (Fin n)`, the descended
matrix subspace `W = {a : Matrix (Fin n) (Fin n) L | ∀ g i j, a (ρ g i) (ρ g j) = g (a i j)}`
contains a `K`-basis of `Matrix (Fin n) (Fin n) K` of size `n * n`, containing `1` (or with
`1` in its `F`-span)! -/
lemma galois_matrix_descent_basis
    {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    {n : ℕ} (ρ : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n)) :
    ∃ (e : Fin (n * n) → Matrix (Fin n) (Fin n) L),
      (∀ (a : Fin (n * n)) (g : L ≃ₐ[F] L) (i j : Fin n),
        e a (ρ g i) (ρ g j) = g (e a i j)) ∧
      (∃ c1 : Fin (n * n) → F, (1 : Matrix (Fin n) (Fin n) L) = ∑ a, c1 a • e a) ∧
      (∀ A : Matrix (Fin n) (Fin n) L, ∃ c : Fin (n * n) → L, A = ∑ a, c a • e a) := by
  classical
  let H := L ≃ₐ[F] L
  let act : H → Equiv.Perm (Fin n × Fin n) := fun g =>
    { toFun := fun p => (ρ g p.1, ρ g p.2)
      invFun := fun p => (ρ g⁻¹ p.1, ρ g⁻¹ p.2)
      left_inv := fun ⟨i, j⟩ => by simp [← map_mul]
      right_inv := fun ⟨i, j⟩ => by simp [← map_mul] }
  letI : MulAction H (Fin n × Fin n) :=
    { smul := fun g p => act g p
      one_smul := fun ⟨i, j⟩ => by change (ρ 1 i, ρ 1 j) = (i, j); simp
      mul_smul := fun g h ⟨i, j⟩ => by
        change (ρ (g * h) i, ρ (g * h) j) = (ρ g (ρ h i), ρ g (ρ h j))
        simp [map_mul] }
  let orb := MulAction.orbitRel.Quotient H (Fin n × Fin n)
  let rep : orb → Fin n × Fin n := Quotient.out
  let stab : orb → Subgroup H := fun o => MulAction.stabilizer H (rep o)
  let fixF : orb → IntermediateField F L := fun o => IntermediateField.fixedField (stab o)
  -- For each orbit `o`, pick an `F`-basis of `fixF o` indexed by `Fin (finrank F (fixF o))`.
  -- Its size equals `|orbit (rep o)|` by Galois correspondence + orbit-stabilizer!
  have hcard_eq : ∀ o : orb,
      Module.finrank F (fixF o) = Fintype.card (MulAction.orbit H (rep o)) := fun o => by
    have h1 := IntermediateField.finrank_fixedField_eq_card (stab o)
    have h2 : Module.finrank F (fixF o) * Module.finrank (fixF o) L = Module.finrank F L :=
      Module.finrank_mul_finrank F (fixF o) L
    have h3 : Module.finrank F L = Fintype.card H := by
      rw [← Nat.card_eq_fintype_card]; exact (IsGalois.card_aut_eq_finrank F L).symm
    have h4 : Fintype.card (MulAction.orbit H (rep o)) * Fintype.card (stab o) = Fintype.card H := by
      have := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (rep o)
      exact this
    have hpos : 0 < Fintype.card (stab o) := Fintype.card_pos
    have h1' : Module.finrank (fixF o) L = Fintype.card (stab o) := by
      simpa [Nat.card_eq_fintype_card] using h1
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h4, ← h3, ← h2, h1'])
  let mkMat : ∀ (o : orb), fixF o → Matrix (Fin n) (Fin n) L := fun o d i j =>
    if h : ∃ g : H, g • rep o = (i, j) then (Classical.choose h) d.1 else 0
  have hmkMat_eq : ∀ (o : orb) (d : fixF o) (g : H),
      mkMat o d (ρ g (rep o).1) (ρ g (rep o).2) = g d.1 := by
    intro o d g
    have hex : ∃ g' : H, g' • rep o = (ρ g (rep o).1, ρ g (rep o).2) := ⟨g, rfl⟩
    change (if h : ∃ g' : H, g' • rep o = (ρ g (rep o).1, ρ g (rep o).2)
      then (Classical.choose h) d.1 else 0) = g d.1
    rw [dite_eq_left hex]
    have hg' := Classical.choose_spec hex
    let s : H := g⁻¹ * Classical.choose hex
    have hs : s ∈ stab o := by
      change (g⁻¹ * Classical.choose hex) • rep o = rep o
      rw [mul_smul, hg']
      change (ρ g⁻¹ (ρ g (rep o).1), ρ g⁻¹ (ρ g (rep o).2)) = rep o
      simp [← map_mul]
    have hfix : s d.1 = d.1 := d.2 ⟨s, hs⟩
    have := congrArg g hfix
    change g ((g⁻¹ * Classical.choose hex) d.1) = g d.1 at this
    rwa [show g ((g⁻¹ * Classical.choose hex) d.1) = (Classical.choose hex) d.1 by
      change (g * (g⁻¹ * Classical.choose hex)) d.1 = _
      rw [← mul_assoc, mul_inv_cancel, one_mul]] at this
  have hmkMat_desc : ∀ (o : orb) (d : fixF o) (g : H) (i j : Fin n),
      mkMat o d (ρ g i) (ρ g j) = g (mkMat o d i j) := by
    intro o d g i j
    by_cases h : ∃ g₀ : H, g₀ • rep o = (i, j)
    · obtain ⟨g₀, hg₀⟩ := h
      have hi : i = ρ g₀ (rep o).1 := (congrArg Prod.fst hg₀).symm
      have hj : j = ρ g₀ (rep o).2 := (congrArg Prod.snd hg₀).symm
      rw [hi, hj, hmkMat_eq o d g₀,
        show ρ g (ρ g₀ (rep o).1) = ρ (g * g₀) (rep o).1 by simp [map_mul],
        show ρ g (ρ g₀ (rep o).2) = ρ (g * g₀) (rep o).2 by simp [map_mul],
        hmkMat_eq o d (g * g₀)]
      rfl
    · have h' : ¬ ∃ g₁ : H, g₁ • rep o = (ρ g i, ρ g j) := by
        rintro ⟨g₁, hg₁⟩
        apply h; refine ⟨g⁻¹ * g₁, ?_⟩
        rw [mul_smul, hg₁]
        change (ρ g⁻¹ (ρ g i), ρ g⁻¹ (ρ g j)) = (i, j)
        simp [← map_mul]
      change (if h1 : _ then _ else 0) = g (if h2 : _ then _ else 0)
      rw [dite_eq_right h', dite_eq_right h, map_zero]
  -- Total index type `Σ o : orb, Fin (finrank F (fixF o))` has card `n * n`!
  let idx := Σ o : orb, Fin (Module.finrank F (fixF o))
  have hidx_card : Fintype.card idx = n * n := by
    calc Fintype.card idx
        = ∑ o : orb, Module.finrank F (fixF o) := by simp [idx]
      _ = ∑ o : orb, Fintype.card (MulAction.orbit H (rep o)) :=
            Finset.sum_congr rfl fun o _ => hcard_eq o
      _ = Fintype.card (Σ o : orb, MulAction.orbit H (rep o)) := by simp
      _ = Fintype.card (Fin n × Fin n) := Fintype.card_congr
            { toFun := fun ⟨_, p⟩ => p.1
              invFun := fun p =>
                let o : orb := Quotient.mk'' p
                ⟨o, ⟨p, by
                  have hrel : MulAction.orbitRel H (Fin n × Fin n) p (rep o) :=
                    Quotient.exact (Quotient.out_eq o).symm
                  exact hrel⟩⟩
              left_inv := fun ⟨o, ⟨p, hp⟩⟩ => by
                have ho : (Quotient.mk'' p : orb) = o := by
                  obtain ⟨g, hg⟩ := hp
                  have hq : (Quotient.mk'' p : orb) = Quotient.mk'' (rep o) :=
                    Quotient.sound (s := MulAction.orbitRel H (Fin n × Fin n)) ⟨g, hg⟩
                  exact hq.trans (Quotient.out_eq o)
                cases ho; rfl
              right_inv := fun _ => rfl }
      _ = n * n := by simp
  let e_idx : Fin (n * n) ≃ idx := (Fintype.equivFinOfCardEq hidx_card).symm
  let bas : ∀ o : orb, Module.Basis (Fin (Module.finrank F (fixF o))) F (fixF o) :=
    fun o => Module.finBasis F (fixF o)
  let e : Fin (n * n) → Matrix (Fin n) (Fin n) L := fun a =>
    mkMat (e_idx a).1 (bas (e_idx a).1 (e_idx a).2)
  have he_desc : ∀ a g i j, e a (ρ g i) (ρ g j) = g (e a i j) :=
    fun a g i j => hmkMat_desc (e_idx a).1 _ g i j
  -- Every `L`-matrix is an `L`-linear combination of `e` (by Dedekind independence on each orbit)!
  have hspan : ∀ A : Matrix (Fin n) (Fin n) L, ∃ c : Fin (n * n) → L, A = ∑ a, c a • e a := by
    intro A
    have horb_sol : ∀ o : orb, ∃ c : Fin (Module.finrank F (fixF o)) → L,
        ∀ p : MulAction.orbit H (rep o),
          ∑ l, c l * mkMat o (bas o l) p.1.1 p.1.2 = A p.1.1 p.1.2 := by
      intro o
      let m := Module.finrank F (fixF o)
      let eO : Fin m ≃ MulAction.orbit H (rep o) :=
        (Fintype.equivFinOfCardEq (hcard_eq o).symm).symm
      let M : Matrix (Fin m) (Fin m) L := Matrix.of fun r l =>
        mkMat o (bas o l) (eO r).1.1 (eO r).1.2
      -- Rows of `M` correspond to distinct `F`-embeddings `fixF o →ₐ[F] L`, hence `M` is invertible!
      have hM_li : LinearIndependent L (fun r : Fin m => fun l : Fin m => M r l) := by
        have horb_ex : ∀ r : Fin m, ∃ g : H, g • rep o = (eO r).1 := fun r => (eO r).2
        let gO : Fin m → H := fun r => Classical.choose (horb_ex r)
        have hgO : ∀ r : Fin m, gO r • rep o = (eO r).1 := fun r => Classical.choose_spec (horb_ex r)
        let embO : Fin m → (fixF o →ₐ[F] L) := fun r => (gO r).toAlgHom.comp (fixF o).val
        have hemb_inj : Function.Injective embO := by
          intro r₁ r₂ hr
          apply eO.injective; apply Subtype.ext
          have heq_f : ∀ d : fixF o, gO r₁ d.1 = gO r₂ d.1 :=
            fun d => congrArg (fun f : fixF o →ₐ[F] L => f d) hr
          let s : H := (gO r₂)⁻¹ * gO r₁
          have hs_fix : ∀ x ∈ fixF o, s x = x := fun x hx => by
            have h1 := congrArg (fun y => ((gO r₂)⁻¹ : H) y) (heq_f ⟨x, hx⟩)
            have h2 : ((gO r₂)⁻¹ : H) (gO r₁ x) = ((gO r₂)⁻¹ : H) (gO r₂ x) := h1
            have hL : ((gO r₂)⁻¹ : H) (gO r₁ x) = s x := rfl
            have hR : ((gO r₂)⁻¹ : H) (gO r₂ x) = x := by
              change (((gO r₂)⁻¹ * gO r₂ : H) x) = x
              rw [inv_mul_cancel]; rfl
            rw [← hL, h2, hR]
          have hs_mem : s ∈ stab o := by
            rw [← IntermediateField.fixingSubgroup_fixedField (stab o)]
            exact fun x => hs_fix x.1 x.2
          have hsm : gO r₁ • rep o = gO r₂ • rep o := by
            have := congrArg (gO r₂ • ·) (show s • rep o = rep o from hs_mem)
            simpa [s, mul_smul] using this
          exact (hgO r₁).symm.trans (hsm.trans (hgO r₂))
        have hli_hom := (linearIndependent_algHom_toLinearMap F (fixF o) L).comp embO hemb_inj
        rw [Fintype.linearIndependent_iff] at hli_hom ⊢
        intro a ha
        apply hli_hom a
        ext d
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply,
          AlgHom.toLinearMap_apply, smul_eq_mul, LinearMap.zero_apply]
        have hrep := (bas o).sum_repr d
        have hsum_d : ∑ r, a r * embO r (∑ l, (bas o).repr d l • bas o l) =
            ∑ l, ((bas o).repr d l : F) • (∑ r, a r * embO r (bas o l)) := by
          trans ∑ r, ∑ l, a r * (((bas o).repr d l : F) • embO r (bas o l))
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by rw [map_smul]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Algebra.smul_def]; ring
        have h0 : ∀ l : Fin m, ∑ r, a r * embO r (bas o l) = 0 := fun l => by
          have hl : (∑ r, a r * M r l) = 0 := by
            have := congrFun ha l
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
          refine Eq.trans ?_ hl
          refine Finset.sum_congr rfl fun r _ => ?_
          have hg := hgO r
          have hi : (eO r).1.1 = ρ (gO r) (rep o).1 := (congrArg Prod.fst hg).symm
          have hj : (eO r).1.2 = ρ (gO r) (rep o).2 := (congrArg Prod.snd hg).symm
          change a r * (gO r) (bas o l).1 = a r * M r l
          rw [show M r l = mkMat o (bas o l) (eO r).1.1 (eO r).1.2 from rfl, hi, hj, hmkMat_eq]
        rw [show ∑ r, a r * embO r d = ∑ r, a r * embO r (∑ l, (bas o).repr d l • bas o l) by
          rw [hrep], hsum_d]
        exact Finset.sum_eq_zero fun l _ => by rw [h0 l, smul_zero]
      have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr <| by
        intro hd0
        have hnt := Matrix.exists_mulVec_eq_zero_iff.mpr (show M.transpose.det = 0 by rwa [Matrix.det_transpose])
        obtain ⟨v, hv0, hv⟩ := hnt
        have hli := (Fintype.linearIndependent_iff.mp hM_li) v (by
          funext l
          have hl : ∑ r : Fin m, M r l * v r = 0 := by
            have h := congrFun hv l
            change ∑ r : Fin m, M.transpose l r * v r = 0 at h
            exact h
          change (∑ r : Fin m, v r • fun j : Fin m => M r j) l = 0
          rw [Finset.sum_apply]
          trans ∑ r : Fin m, M r l * v r
          · exact Finset.sum_congr rfl fun r _ => mul_comm (v r) (M r l)
          · exact hl)
        exact hv0 (funext fun r => hli r)
      let w : Fin m → L := M⁻¹.mulVec (fun r => A (eO r).1.1 (eO r).1.2)
      have hw : M.mulVec w = fun r => A (eO r).1.1 (eO r).1.2 := by
        have hMi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hMi, Matrix.one_mulVec]
      refine ⟨w, fun p => ?_⟩
      let r := eO.symm p
      have hpr : eO r = p := eO.apply_symm_apply p
      have hr := congrFun hw r
      have hr' : ∑ l : Fin m, M r l * w l = A (eO r).1.1 (eO r).1.2 := hr
      rw [hpr] at hr'
      refine Eq.trans ?_ hr'
      exact Finset.sum_congr rfl fun l _ => by
        change w l * mkMat o (bas o l) p.1.1 p.1.2 = M r l * w l
        rw [mul_comm (w l), show M r l = mkMat o (bas o l) (eO r).1.1 (eO r).1.2 from rfl, hpr]
    choose c_orb hc_orb using horb_sol
    refine ⟨fun a => c_orb (e_idx a).1 (e_idx a).2, ?_⟩
    ext i j
    rw [Matrix.sum_apply]
    let o : orb := Quotient.mk'' (i, j)
    have hmem : (i, j) ∈ MulAction.orbit H (rep o) :=
      Quotient.exact (Quotient.out_eq o).symm
    have hzero : ∀ o' : orb, o' ≠ o → ∀ l : Fin (Module.finrank F (fixF o')),
        mkMat o' (bas o' l) i j = 0 := fun o' hne l => by
      have hno : ¬ ∃ g : H, g • rep o' = (i, j) := by
        rintro ⟨g, hg⟩
        apply hne
        have hs : (Quotient.mk'' (i, j) : orb) = Quotient.mk'' (rep o') :=
          Quotient.sound (s := MulAction.orbitRel H (Fin n × Fin n)) ⟨g, hg⟩
        exact (Quotient.out_eq o').symm.trans hs.symm
      dsimp only [mkMat]
      rw [dite_eq_right hno]
    have hreidx : ∑ a : Fin (n * n), c_orb (e_idx a).1 (e_idx a).2 * e a i j =
        ∑ p : idx, c_orb p.1 p.2 * mkMat p.1 (bas p.1 p.2) i j :=
      Fintype.sum_equiv e_idx _ _ fun _ => rfl
    change A i j = ∑ a : Fin (n * n), c_orb (e_idx a).1 (e_idx a).2 * e a i j
    rw [hreidx, Fintype.sum_sigma, Finset.sum_eq_single o]
    · exact (hc_orb o ⟨(i, j), hmem⟩).symm
    · intro o' _ hne; exact Finset.sum_eq_zero fun l _ => by rw [hzero o' hne l, mul_zero]
    · intro h; exact (h (Finset.mem_univ o)).elim
  -- Since `1` is fixed by `ρ` and `e` is an `L`-basis of `M(L)`, its coordinates lie in `F`!
  have h1_in_F : ∃ c1 : Fin (n * n) → F, (1 : Matrix (Fin n) (Fin n) L) = ∑ a, c1 a • e a := by
    obtain ⟨c, hc⟩ := hspan 1
    have hli_e : LinearIndependent L e := by
      -- Since `|Fin (n*n)| = finrank L (Matrix (Fin n) (Fin n) L)` and `e` spans, `e` is a basis!
      have hsp_top : Submodule.span L (Set.range e) = ⊤ := by
        apply le_antisymm le_top
        intro A _
        obtain ⟨ca, hca⟩ := hspan A
        rw [hca]
        exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      have hcard : Fintype.card (Fin (n * n)) = Module.finrank L (Matrix (Fin n) (Fin n) L) := by
        simp [Module.finrank_matrix, Fintype.card_fin]
      exact linearIndependent_of_top_le_span_of_card_eq_finrank hsp_top.ge hcard
    have hc_fix : ∀ (g : H) (a : Fin (n * n)), g (c a) = c a := fun g a => by
      have h1g : (1 : Matrix (Fin n) (Fin n) L) = ∑ b, g (c b) • e b := by
        ext i j
        have hi := congrArg (fun M : Matrix (Fin n) (Fin n) L => g (M (ρ g⁻¹ i) (ρ g⁻¹ j))) hc
        have hLHS : g ((1 : Matrix (Fin n) (Fin n) L) (ρ g⁻¹ i) (ρ g⁻¹ j)) =
            (1 : Matrix (Fin n) (Fin n) L) i j := by
          simp [Matrix.one_apply, (ρ g⁻¹).injective.eq_iff]
        rw [hLHS, Matrix.sum_apply, map_sum] at hi
        rw [hi, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
        congr 1
        have := he_desc b g (ρ g⁻¹ i) (ρ g⁻¹ j)
        simpa [← map_mul] using this.symm
      have hdiff : ∑ b, (g (c b) - c b) • e b = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← h1g, ← hc, sub_self]
      exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli_e) _ hdiff a)
    have hc_in_F : ∀ a, ∃ r : F, algebraMap F L r = c a := fun a => by
      have hmem : c a ∈ IntermediateField.fixedField (⊤ : Subgroup H) := fun ⟨g, _⟩ => hc_fix g a
      rw [IsGalois.fixedField_top] at hmem
      exact hmem
    choose c1 hc1 using hc_in_F
    refine ⟨c1, hc.trans (Finset.sum_congr rfl fun a _ => ?_)⟩
    ext i j; simp [Algebra.smul_def, hc1 a]
  exact ⟨e, he_desc, h1_in_F, hspan⟩

end
end V4UMPA
