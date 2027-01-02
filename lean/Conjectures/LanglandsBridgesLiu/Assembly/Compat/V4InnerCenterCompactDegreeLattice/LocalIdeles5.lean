-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.LocalIdeles5.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 ba62e633ceed4d85707d62a7f4deb3f431de6a10f20c1779f8e8a9e7f1cf1fd5.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalOrbit
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalDeg
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles4
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open MvPolynomial LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleDivisor LB4Liuxiv.FunctionFieldPrincipalDegree
open scoped Matrix

section CenterDivisors

private lemma center_step5_div_aux {p n r : ℕ} [Fact p.Prime]
    {F kF kL : Type} [Field F] [Field kF] [Field kL]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra kF F] [Algebra (RatFunc kF) F]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkL : IsGlobalFunctionField kL L)
    [CharP (AlgebraicClosure F) p]
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ lc v)
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (w0 : ∀ v : {v : ValuationSubring F // IsDiscreteValuationRing v}, ValuationSubring L)
    [∀ v, IsDiscreteValuationRing (w0 v)]
    (hw0_comap : ∀ v, (w0 v).comap (algebraMap F L) = v.val)
    (placeToF : GlobalFunctionFieldPlace kL L → {v : ValuationSubring F // IsDiscreteValuationRing v})
    (hplace_val : ∀ wP, (placeToF wP).val = wP.valSubring.comap (algebraMap F L))
    (hv_trans : ∀ v (wP : GlobalFunctionFieldPlace kL L),
      wP.valSubring.comap (algebraMap F L) = v.val → ∃ g : L ≃ₐ[F] L, wP.valSubring = (w0 v).comap g.toRingHom)
    (γL : ∀ v, (V v).ValueGroup)
    (hγL_pos : ∀ v, 0 < γL v)
    (hγL_lt1 : ∀ v, γL v < 1)
    (hval_zpow : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      v (i : Fin n), ∃ m : ℤ, Valued.v ((a.val v).val.val i i) = γL v ^ m)
    (hval_stab : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      v (gL : L ≃ₐ[F] L) (i : Fin n),
      (w0 v).comap gL.toRingHom = w0 v →
      Valued.v ((a.val v).val.val (σL gL i) (σL gL i)) = Valued.v ((a.val v).val.val i i))
    (hσL_def : ∀ gL : L ≃ₐ[F] L, σL gL = σ (AlgEquiv.liftNormal gL (AlgebraicClosure F))) :
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    ∃ (divFun : Subgroup.center A → Fin n → GlobalFunctionFieldPlace kL L → ℤ)
      (divOf : Subgroup.center A → Fin n → (GlobalFunctionFieldPlace kL L →₀ ℤ))
      (gOfPlace : GlobalFunctionFieldPlace kL L → (L ≃ₐ[F] L)),
      (∀ a i wP, divOf a i wP = divFun a i wP) ∧
      (∀ a i wP, divFun a i wP =
        valOrdAt (γL (placeToF wP)) ((a.val (placeToF wP)).val.val (σL (gOfPlace wP) i) (σL (gOfPlace wP) i))) ∧
      (∀ (a : Subgroup.center A) (i : Fin n) (v : P) (wP : GlobalFunctionFieldPlace kL L)
        (g : L ≃ₐ[F] L), placeToF wP = v → (w0 v).comap g.toRingHom = wP.valSubring →
        divFun a i wP = valOrdAt (γL v) ((a.val v).val.val (σL g i) (σL g i))) ∧
      (∀ i, divOf 1 i = 0) ∧
      (∀ a b i, divOf (a * b) i = divOf a i + divOf b i) ∧
      (∀ a i, divOf a⁻¹ i = -divOf a i) ∧
      (∀ (a : Subgroup.center A) (e : Fin n → ℤ),
        (∑ i : Fin n, e i • w i) ∈ AddSubgroup.closure ((fun d' => d'.1) '' (D : Set (TcV.X r × TcV.X r))) →
        ∑ i : Fin n, e i • divOf a i = 0) ∧
      (∀ (a : Subgroup.center A) (g : L ≃ₐ[F] L) (i : Fin n) (wP : GlobalFunctionFieldPlace kL L),
        letI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
        let wg := wP.valSubring.comap g.toRingHom
        letI : IsDiscreteValuationRing wg := dvr_comap_ringEquiv wP.valSubring g.toRingEquiv
        divOf a (σL g i) wP = divOf a i (placeEquiv hkL ⟨wg, inferInstance⟩)) := by
  classical
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let gOfPlace : GlobalFunctionFieldPlace kL L → (L ≃ₐ[F] L) := fun wP =>
    Classical.choose (hv_trans (placeToF wP) wP (hplace_val wP).symm)
  have hgOf_spec : ∀ wP : GlobalFunctionFieldPlace kL L,
      (w0 (placeToF wP)).comap (gOfPlace wP).toRingHom = wP.valSubring := fun wP =>
    (Classical.choose_spec (hv_trans (placeToF wP) wP (hplace_val wP).symm)).symm
  let divFun : Subgroup.center A → Fin n → GlobalFunctionFieldPlace kL L → ℤ := fun a i wP =>
    valOrdAt (γL (placeToF wP)) ((a.val (placeToF wP)).val.val (σL (gOfPlace wP) i) (σL (gOfPlace wP) i))
  have hdiv_indep : ∀ (a : Subgroup.center A) (i : Fin n) (v : P) (wP : GlobalFunctionFieldPlace kL L)
      (g : L ≃ₐ[F] L), placeToF wP = v → (w0 v).comap g.toRingHom = wP.valSubring →
      divFun a i wP = valOrdAt (γL v) ((a.val v).val.val (σL g i) (σL g i)) := by
    intro a i v wP g hv hg
    subst hv
    have hstab : (w0 (placeToF wP)).comap (gOfPlace wP * g⁻¹).toRingHom = w0 (placeToF wP) := by
      ext z; change gOfPlace wP (g⁻¹ z) ∈ w0 (placeToF wP) ↔ z ∈ w0 (placeToF wP)
      change g⁻¹ z ∈ (w0 (placeToF wP)).comap (gOfPlace wP).toRingHom ↔ _
      rw [hgOf_spec wP, ← hg]; change g (g⁻¹ z) ∈ w0 (placeToF wP) ↔ _; simp
    have heq := hval_stab a (placeToF wP) (gOfPlace wP * g⁻¹) (σL g i) hstab
    rw [show σL (gOfPlace wP * g⁻¹) (σL g i) = σL (gOfPlace wP) i by
      rw [map_mul, map_inv, Equiv.Perm.mul_apply]; simp] at heq
    exact valOrdAt_eq_of_val_eq (hγL_pos _) (hγL_lt1 _) heq (hval_zpow a (placeToF wP) (σL g i))
  have hdiv_fin : ∀ (a : Subgroup.center A) (i : Fin n), (Function.support (divFun a i)).Finite :=
    fun a i => by
      have hbad : {v : P | a.val v ∉ K v}.Finite := Filter.eventually_cofinite.mp a.val.property
      have hfib : ∀ v : P, {wP : GlobalFunctionFieldPlace kL L | placeToF wP = v}.Finite := fun v => by
        let φ : (L ≃ₐ[F] L) → GlobalFunctionFieldPlace kL L := fun g =>
          letI := (dvr_comap_algEquiv v.val (w0 v) (hw0_comap v) g).1
          placeEquiv hkL ⟨(w0 v).comap g.toRingHom, inferInstance⟩
        refine (Set.finite_range φ).subset fun wP hwP => ?_
        obtain ⟨g, hg⟩ := hv_trans v wP ((hplace_val wP).symm.trans (congrArg Subtype.val hwP))
        exact ⟨g, GlobalFunctionFieldPlace.ext_valSubring hg.symm⟩
      refine (hbad.biUnion fun v _ => hfib v).subset fun wP hwP => ?_
      refine Set.mem_biUnion (show a.val (placeToF wP) ∉ K (placeToF wP) from fun hmem => hwP ?_) rfl
      obtain ⟨t0, ha_T, _, _⟩ := hZ_loc a (placeToF wP)
      have hv1 := val_diag_one_of_le (a.val (placeToF wP)).val (fun j => TcV.ev t0 (w j)) ha_T
        (σL (gOfPlace wP) i) (((hK _ _).mp hmem _ _).1) (((hK _ _).mp hmem _ _).2)
      exact valOrdAt_eq_zero_of_one (hγL_pos _) (hγL_lt1 _) hv1
  let divOf : Subgroup.center A → Fin n → (GlobalFunctionFieldPlace kL L →₀ ℤ) := fun a i =>
    Finsupp.ofSupportFinite (divFun a i) (hdiv_fin a i)
  have hdiv_one : ∀ i, divOf 1 i = 0 := fun i => by
    ext wP; change divFun 1 i wP = 0
    dsimp only [divFun]
    have h1 : ((1 : Subgroup.center A).val (placeToF wP)).val.val
        (σL (gOfPlace wP) i) (σL (gOfPlace wP) i) = (1 : E (placeToF wP)) := by
      change (1 : Matrix (Fin n) (Fin n) (E (placeToF wP))) _ _ = 1
      exact Matrix.one_apply_eq _
    rw [h1]
    exact valOrdAt_eq_zero_of_one (hγL_pos _) (hγL_lt1 _) (map_one _)
  have hdiv_mul : ∀ a b i, divOf (a * b) i = divOf a i + divOf b i := fun a b i => by
    ext wP; change divFun (a * b) i wP = divFun a i wP + divFun b i wP
    obtain ⟨ta, ha_T, _, _⟩ := hZ_loc a (placeToF wP)
    obtain ⟨tb, hb_T, _, _⟩ := hZ_loc b (placeToF wP)
    have hmul_diag : ((a * b).val (placeToF wP)).val.val (σL (gOfPlace wP) i) (σL (gOfPlace wP) i) =
        (a.val (placeToF wP)).val.val (σL (gOfPlace wP) i) (σL (gOfPlace wP) i) *
        (b.val (placeToF wP)).val.val (σL (gOfPlace wP) i) (σL (gOfPlace wP) i) := by
      change ((a.val (placeToF wP)).val.val * (b.val (placeToF wP)).val.val) _ _ = _
      rw [ha_T, hb_T, TcV.T, TcV.T, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    dsimp only [divFun]; rw [hmul_diag]
    exact valOrdAt_mul (hγL_pos _) (hγL_lt1 _) (hval_zpow a _ _) (hval_zpow b _ _)
  have hdiv_inv : ∀ a i, divOf a⁻¹ i = -divOf a i := fun a i => by
    ext wP; have h := congrArg (fun D0 => D0 wP) (hdiv_mul a a⁻¹ i)
    rw [mul_inv_cancel, hdiv_one i] at h; simp at h ⊢; omega
  have hdiv_rel : ∀ (a : Subgroup.center A) (e : Fin n → ℤ),
      (∑ i : Fin n, e i • w i) ∈ AddSubgroup.closure ((fun d' => d'.1) '' (D : Set (TcV.X r × TcV.X r))) →
      ∑ i : Fin n, e i • divOf a i = 0 := fun a e he => by
    ext wP
    have hqsat : (∑ i : Fin n, e i • w (σ (AlgEquiv.liftNormal (gOfPlace wP) B) i)) ∈ qSat D :=
      qSat_sigma_comb_aux hS hmd σ hσ_G e he (AlgEquiv.liftNormal (gOfPlace wP) B)
    rw [← hσL_def (gOfPlace wP)] at hqsat
    obtain ⟨k0, hk0_pos, hk0_Q⟩ := qSat_torsion_multiple D hqsat
    obtain ⟨t0, ha_T, ht0_D, _⟩ := hZ_loc a (placeToF wP)
    have hsum_ord : ∑ i : Fin n, e i * divFun a i wP = 0 :=
      div_rel_ord_aux w D t0 ht0_D (γL (placeToF wP)) (hγL_pos _) (hγL_lt1 _)
        (σL (gOfPlace wP)) e k0 hk0_pos hk0_Q (fun i => divFun a i wP) fun i => by
          obtain ⟨m, hm⟩ := hval_zpow a (placeToF wP) (σL (gOfPlace wP) i)
          have hdiv_m : divFun a i wP = m := valOrdAt_spec (hγL_pos _) (hγL_lt1 _) hm
          rw [hdiv_m]; simpa [ha_T, TcV.T, Matrix.diagonal_apply_eq] using hm
    rw [show (∑ i : Fin n, e i • divOf a i) wP = ∑ i : Fin n, e i * divFun a i wP by
      simp [divOf]]
    exact hsum_ord
  have hdiv_gal : ∀ (a : Subgroup.center A) (g : L ≃ₐ[F] L) (i : Fin n) (wP : GlobalFunctionFieldPlace kL L),
      letI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
      let wg := wP.valSubring.comap g.toRingHom
      letI : IsDiscreteValuationRing wg := dvr_comap_ringEquiv wP.valSubring g.toRingEquiv
      divOf a (σL g i) wP = divOf a i (placeEquiv hkL ⟨wg, inferInstance⟩) := by
    intro a g i wP
    haveI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
    let wg := wP.valSubring.comap g.toRingHom
    haveI : IsDiscreteValuationRing wg := dvr_comap_ringEquiv wP.valSubring g.toRingEquiv
    let wgP := placeEquiv hkL ⟨wg, inferInstance⟩
    have hv_eq : placeToF wgP = placeToF wP := Subtype.ext (by
      rw [hplace_val wgP, hplace_val wP]
      ext c; change g (algebraMap F L c) ∈ wP.valSubring ↔ algebraMap F L c ∈ wP.valSubring
      rw [g.commutes])
    have hg_eq : (w0 (placeToF wP)).comap (gOfPlace wP * g).toRingHom = wgP.valSubring := by
      ext z; change gOfPlace wP (g z) ∈ w0 (placeToF wP) ↔ g z ∈ wP.valSubring
      change g z ∈ (w0 (placeToF wP)).comap (gOfPlace wP).toRingHom ↔ _
      rw [hgOf_spec wP]
    change divFun a (σL g i) wP = divFun a i wgP
    rw [hdiv_indep a i (placeToF wP) wgP (gOfPlace wP * g) hv_eq hg_eq, map_mul, Equiv.Perm.mul_apply]
  exact ⟨divFun, divOf, gOfPlace, fun _ _ _ => rfl, fun _ _ _ => rfl, hdiv_indep,
    hdiv_one, hdiv_mul, hdiv_inv, hdiv_rel, hdiv_gal⟩

open Classical in
private lemma center_step6_weighted_aux {p n r s : ℕ} [Fact p.Prime]
    {F kF kL : Type} [Field F] [Field kF] [Field kL]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra kF F] [Algebra (RatFunc kF) F]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkF : IsGlobalFunctionField kF F) (hkL : IsGlobalFunctionField kL L) (dKL : ℕ)
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ lc v)
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (hσL_eq : ∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (gL : L ≃ₐ[F] L),
      (∀ x : L, g x.val = (gL x).val) → σ g = σL gL)
    (hσL_def : ∀ gL : L ≃ₐ[F] L, σL gL = σ (AlgEquiv.liftNormal gL (AlgebraicClosure F)))
    (w0 : ∀ v : {v : ValuationSubring F // IsDiscreteValuationRing v}, ValuationSubring L)
    [∀ v, IsDiscreteValuationRing (w0 v)]
    (hw0_comap : ∀ v, (w0 v).comap (algebraMap F L) = v.val)
    (e_v f_v : {v : ValuationSubring F // IsDiscreteValuationRing v} → ℕ)
    (he_pos : ∀ v, 0 < e_v v)
    (hv_comap_g : ∀ v (g : L ≃ₐ[F] L),
      letI := (dvr_comap_algEquiv v.val (w0 v) (hw0_comap v) g).1
      (placeEquiv hkL ⟨(w0 v).comap g.toRingHom, inferInstance⟩).valSubring.comap (algebraMap F L) = v.val)
    (hv_trans : ∀ v (wP : GlobalFunctionFieldPlace kL L),
      wP.valSubring.comap (algebraMap F L) = v.val → ∃ g : L ≃ₐ[F] L, wP.valSubring = (w0 v).comap g.toRingHom)
    (hv_fib : ∀ v (wP : GlobalFunctionFieldPlace kL L),
      wP.valSubring.comap (algebraMap F L) = v.val →
      (Finset.univ.filter fun g : L ≃ₐ[F] L => (w0 v).comap g.toRingHom = wP.valSubring).card = e_v v * f_v v)
    (hv_deg : ∀ v (wP : GlobalFunctionFieldPlace kL L),
      wP.valSubring.comap (algebraMap F L) = v.val →
      dKL * wP.degree = f_v v * (placeEquiv hkF v).degree)
    (γL : ∀ v, (V v).ValueGroup)
    (hγL_pos : ∀ v, 0 < γL v) (hγL_lt1 : ∀ v, γL v < 1)
    (γ : ∀ v, (V v).ValueGroup)
    (hγ_bd : ∀ v, 0 < γ v ∧ γ v < 1)
    (hγL_pow : ∀ v, γL v ^ e_v v = γ v)
    (placeToF : GlobalFunctionFieldPlace kL L → {v : ValuationSubring F // IsDiscreteValuationRing v})
    (hplace_val : ∀ wP, (placeToF wP).val = wP.valSubring.comap (algebraMap F L))
    (divFun : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
      Fin n → GlobalFunctionFieldPlace kL L → ℤ)
    (divOf : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
      Fin n → (GlobalFunctionFieldPlace kL L →₀ ℤ))
    (gOfPlace : GlobalFunctionFieldPlace kL L → (L ≃ₐ[F] L))
    (hdivOf_eq : ∀ a i wP, divOf a i wP = divFun a i wP)
    (hdivFun_eq : ∀ a i wP, divFun a i wP =
      valOrdAt (γL (placeToF wP)) ((a.val (placeToF wP)).val.val (σL (gOfPlace wP) i) (σL (gOfPlace wP) i)))
    (hdiv_indep : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      (i : Fin n) (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) (wP : GlobalFunctionFieldPlace kL L)
      (g : L ≃ₐ[F] L), placeToF wP = v → (w0 v).comap g.toRingHom = wP.valSubring →
      divFun a i wP = valOrdAt (γL v) ((a.val v).val.val (σL g i) (σL g i)))
    (hval_zpow : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      v (i : Fin n), ∃ m : ℤ, Valued.v ((a.val v).val.val i i) = γL v ^ m)
    (hval_blk : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      v (i j0 : Fin n), w i - w j0 ∈ qSat D →
      Valued.v ((a.val v).val.val j0 j0) = Valued.v ((a.val v).val.val i i))
    (O_orb : Fin s → Finset (Fin n))
    (χ : ∀ (α : Fin s) (v), H v →* ((V v).valuation.Completion)ˣ)
    (degFull : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →*
      Multiplicative (Fin s → ℤ))
    (hO_inv : ∀ α (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) i, σ g i ∈ O_orb α ↔ i ∈ O_orb α)
    (hO_trans : ∀ α i j, i ∈ O_orb α → j ∈ O_orb α →
      ∃ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, w (σ g i) - w j ∈ qSat D)
    (hχ_T : ∀ α v t (h : H v), h.val.val = TcV.T w t → χ α v h = ∏ i ∈ O_orb α, TcV.ev t (w i))
    (hχ_val_zpow : ∀ α v (h : H v), ∃ m : ℤ, Valued.v (χ α v h).val = γ v ^ m)
    (hdeg_eq : ∀ x α, Multiplicative.toAdd (degFull x) α =
      ∑ᶠ v, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v)).val)
    (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
    (α : Fin s) (i : Fin n) (hi : i ∈ O_orb α) :
    ((O_orb α).card : ℤ) * (dKL : ℤ) * LB4Liuxiv.FunctionFieldIdeleDegree.weighted (divOf a i) =
      (Fintype.card (L ≃ₐ[F] L) : ℤ) * Multiplicative.toAdd (degFull a.val) α := by
  classical
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  rw [hdeg_eq a.val α]
  have hfib_fin : ∀ v : P, {wP : GlobalFunctionFieldPlace kL L | placeToF wP = v}.Finite := fun v => by
    let φ : (L ≃ₐ[F] L) → GlobalFunctionFieldPlace kL L := fun g =>
      letI := (dvr_comap_algEquiv v.val (w0 v) (hw0_comap v) g).1
      placeEquiv hkL ⟨(w0 v).comap g.toRingHom, inferInstance⟩
    exact (Set.finite_range φ).subset fun wP hwP => by
      obtain ⟨g, hg⟩ := hv_trans v wP ((hplace_val wP).symm.trans (congrArg Subtype.val hwP))
      exact ⟨g, GlobalFunctionFieldPlace.ext_valSubring hg.symm⟩
  have hlocal : ∀ v : P,
      ((O_orb α).card : ℤ) * (dKL : ℤ) *
        (∑ wP ∈ (hfib_fin v).toFinset, (wP.degree : ℤ) * divFun a i wP) =
      (Fintype.card (L ≃ₐ[F] L) : ℤ) * (((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (a.val v)).val) := by
    intro v
    let f_v_ord : Fin n → ℤ := fun j0 => valOrdAt (γL v) ((a.val v).val.val j0 j0)
    have hblk_const : ∀ j1 j2 : Fin n, w j1 - w j2 ∈ qSat D → f_v_ord j2 = f_v_ord j1 :=
      fun j1 j2 hq => valOrdAt_eq_of_val_eq (hγL_pos v) (hγL_lt1 v) (hval_blk a v j1 j2 hq) (hval_zpow a v j1)
    have hsum_fib : (e_v v : ℤ) * (dKL : ℤ) *
        (∑ wP ∈ (hfib_fin v).toFinset, (wP.degree : ℤ) * divFun a i wP) =
        ((placeEquiv hkF v).degree : ℤ) * ∑ g : L ≃ₐ[F] L, f_v_ord (σL g i) :=
      local_sum_fib_aux hkF hkL placeToF hplace_val v (w0 v) (hw0_comap v)
        dKL (e_v v) (f_v v) (hv_comap_g v) (hv_fib v) (hv_deg v) (hfib_fin v) σL i
        (divFun a i) f_v_ord (fun wP g hwv hg => hdiv_indep a i v wP g hwv hg)
    have hgal_orb : ((O_orb α).card : ℤ) * ∑ g : L ≃ₐ[F] L, f_v_ord (σL g i) =
        (Fintype.card (L ≃ₐ[F] L) : ℤ) * ∑ j0 ∈ O_orb α, f_v_ord j0 :=
      gal_orb_sum_aux σL (O_orb α) f_v_ord i
        (fun g j0 => by rw [hσL_def g]; exact hO_inv α (AlgEquiv.liftNormal g B) j0)
        fun j0 hj0 => by
          obtain ⟨gB, hgB⟩ := hO_trans α i j0 hi hj0
          let gL : L ≃ₐ[F] L := AlgEquiv.restrictNormal gB L
          have hσ_eq : σ gB = σL gL := hσL_eq gB gL fun x =>
            (AlgEquiv.restrictNormal_commutes gB L x).symm
          rw [hσ_eq] at hgB
          exact ⟨gL, (hblk_const _ _ hgB).symm, fun h => by
            rw [hσL_def h]
            exact (hblk_const _ _ (sigma_preserves_qSat p n r F hS hmd σ hσ_G (AlgEquiv.liftNormal h B) hgB)).symm⟩
    have hsum_chi : ∑ j0 ∈ O_orb α, f_v_ord j0 =
        (e_v v : ℤ) * valOrdAt (γ v) (χ α v (a.val v)).val := by
      obtain ⟨t0, ha_T, _, _⟩ := hZ_loc a v
      exact sum_chi_ord_aux (O_orb α) (fun j0 => TcV.ev t0 (w j0)) (χ α v (a.val v))
        (hχ_T α v t0 (a.val v) ha_T) (γL v) (γ v) (hγL_pos v) (hγL_lt1 v)
        (hγ_bd v).1 (hγ_bd v).2 (e_v v) (hγL_pow v) f_v_ord
        (fun j0 => by
          obtain ⟨m, hm⟩ := hval_zpow a v j0
          have hf_eq : f_v_ord j0 = m := valOrdAt_spec (hγL_pos v) (hγL_lt1 v) hm
          rw [hf_eq]; simpa [ha_T, TcV.T, Matrix.diagonal_apply_eq] using hm)
        (hχ_val_zpow α v (a.val v))
    have he_mul : (e_v v : ℤ) * (((O_orb α).card : ℤ) * (dKL : ℤ) *
          (∑ wP ∈ (hfib_fin v).toFinset, (wP.degree : ℤ) * divFun a i wP)) =
        (e_v v : ℤ) * ((Fintype.card (L ≃ₐ[F] L) : ℤ) *
          (((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (a.val v)).val)) :=
      calc (e_v v : ℤ) * (((O_orb α).card : ℤ) * (dKL : ℤ) *
            (∑ wP ∈ (hfib_fin v).toFinset, (wP.degree : ℤ) * divFun a i wP))
          = ((O_orb α).card : ℤ) * ((e_v v : ℤ) * (dKL : ℤ) *
            (∑ wP ∈ (hfib_fin v).toFinset, (wP.degree : ℤ) * divFun a i wP)) := by ring
        _ = ((placeEquiv hkF v).degree : ℤ) *
            (((O_orb α).card : ℤ) * ∑ g : L ≃ₐ[F] L, f_v_ord (σL g i)) := by rw [hsum_fib]; ring
        _ = ((placeEquiv hkF v).degree : ℤ) *
            ((Fintype.card (L ≃ₐ[F] L) : ℤ) * ∑ j0 ∈ O_orb α, f_v_ord j0) := by rw [hgal_orb]
        _ = (e_v v : ℤ) * ((Fintype.card (L ≃ₐ[F] L) : ℤ) *
            (((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (a.val v)).val)) := by
            rw [hsum_chi]; ring
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (he_pos v).ne') he_mul
  let S_bad : Finset P := (Filter.eventually_cofinite.mp a.val.property).toFinset
  have hL_sum : LB4Liuxiv.FunctionFieldIdeleDegree.weighted (divOf a i) =
      ∑ v ∈ S_bad, ∑ wP ∈ (hfib_fin v).toFinset, (wP.degree : ℤ) * divFun a i wP := by
    have h1 := weighted_sum_partition_aux placeToF (divOf a i) (fun wP => (wP.degree : ℤ)) S_bad hfib_fin
      fun wP hne => (Set.Finite.mem_toFinset _).mpr fun hm => hne (by
        rw [hdivOf_eq, hdivFun_eq]
        obtain ⟨t0, ha_T, _, _⟩ := hZ_loc a (placeToF wP)
        have hv1 := val_diag_one_of_le (a.val (placeToF wP)).val (fun j => TcV.ev t0 (w j)) ha_T
          (σL (gOfPlace wP) i) (((hK _ _).mp hm _ _).1) (((hK _ _).mp hm _ _).2)
        exact valOrdAt_eq_zero_of_one (hγL_pos _) (hγL_lt1 _) hv1)
    rw [show LB4Liuxiv.FunctionFieldIdeleDegree.weighted (divOf a i) =
      ∑ wP ∈ (divOf a i).support, (wP.degree : ℤ) * divOf a i wP from rfl, h1]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun wP _ => by rw [hdivOf_eq]
  rw [hL_sum, Finset.mul_sum, Finset.sum_congr rfl (fun v _ => hlocal v), ← Finset.mul_sum]
  congr 1
  refine (finsum_eq_sum_of_support_subset _ (s := S_bad) fun v hv => ?_).symm
  exact (Set.Finite.mem_toFinset _).mpr fun hm => hv (by
    obtain ⟨t0, ha_T, _, _⟩ := hZ_loc a v
    have hv_le : ∀ j0, Valued.v (TcV.ev t0 (w j0)).val = 1 := fun j0 => by
      have hv1 := val_diag_one_of_le (a.val v).val (fun j => TcV.ev t0 (w j)) ha_T j0
        (((hK v (a.val v)).mp hm j0 j0).1) (((hK v (a.val v)).mp hm j0 j0).2)
      rwa [ha_T, TcV.T, Matrix.diagonal_apply_eq] at hv1
    have hχ1 : Valued.v (χ α v (a.val v)).val = 1 := by
      rw [hχ_T α v t0 (a.val v) ha_T, show (∏ j0 ∈ O_orb α, TcV.ev t0 (w j0)).val =
        ∏ j0 ∈ O_orb α, (TcV.ev t0 (w j0)).val from map_prod (Units.coeHom _) _ _, map_prod]
      exact Finset.prod_eq_one fun j0 _ => hv_le j0
    dsimp only
    rw [valOrdAt_eq_zero_of_one (hγ_bd v).1 (hγ_bd v).2 hχ1, mul_zero])

private lemma center_step7_hk_K_aux {n r : ℕ}
    {F kL : Type} [Field F] [Field kL]
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkL : IsGlobalFunctionField kL L)
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ lc v)
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (w0 : ∀ v : {v : ValuationSubring F // IsDiscreteValuationRing v}, ValuationSubring L)
    [∀ v, IsDiscreteValuationRing (w0 v)]
    (hw0_comap : ∀ v, (w0 v).comap (algebraMap F L) = v.val)
    (γL : ∀ v, (V v).ValueGroup)
    (hγL_pos : ∀ v, 0 < γL v) (hγL_lt1 : ∀ v, γL v < 1)
    (hval_L : ∀ v (x : Lˣ),
      Valued.v ((UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom) x.val.val) =
      γL v ^ LB4Liuxiv.DiscreteValuationOrder.ord (w0 v).valuation x)
    (placeToF : GlobalFunctionFieldPlace kL L → {v : ValuationSubring F // IsDiscreteValuationRing v})
    (hplace_val : ∀ wP, (placeToF wP).val = wP.valSubring.comap (algebraMap F L))
    (divFun : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
      Fin n → GlobalFunctionFieldPlace kL L → ℤ)
    (divOf : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
      Fin n → (GlobalFunctionFieldPlace kL L →₀ ℤ))
    (hdivOf_eq : ∀ a i wP, divOf a i wP = divFun a i wP)
    (hdiv_indep : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      (i : Fin n) (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) (wP : GlobalFunctionFieldPlace kL L)
      (g : L ≃ₐ[F] L), placeToF wP = v → (w0 v).comap g.toRingHom = wP.valSubring →
      divFun a i wP = valOrdAt (γL v) ((a.val v).val.val (σL g i) (σL g i)))
    (hval_zpow : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      v (i : Fin n), ∃ m : ℤ, Valued.v ((a.val v).val.val i i) = γL v ^ m)
    (hdiv_mul : ∀ a b i, divOf (a * b) i = divOf a i + divOf b i)
    (hdiv_inv : ∀ a i, divOf a⁻¹ i = -divOf a i)
    (a r0 b : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
    (t : Fin r → Lˣ)
    (ht_div : ∀ i : Fin n, divOf (a * r0⁻¹) i = divisor hkL (diagonalUnitsEmbedding hkL (TcV.ev t (w i))))
    (hb_diag : ∀ v (a1 : Fin n), (b.val v).val.val a1 a1 =
      (UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom) (TcV.ev t (w a1)).val.val)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) :
    (a * r0⁻¹ * b⁻¹).val v ∈ K v := by
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let O := fun v : P => (Valued.v (R := E v)).valuationSubring
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let k : Subgroup.center A := a * r0⁻¹ * b⁻¹
  obtain ⟨tk, hk_T, _, _⟩ := hZ_loc k v
  refine (hK v (k.val v)).mpr fun a1 b1 => ?_
  by_cases hab : a1 = b1
  · subst hab
    have hdiv0 : divOf k a1 (placeEquiv hkL ⟨w0 v, inferInstance⟩) = 0 := by
      have hk_eq : k = (a * r0⁻¹) * b⁻¹ := rfl
      rw [hk_eq, hdiv_mul, hdiv_inv]
      rw [Finsupp.add_apply, Finsupp.neg_apply, ht_div a1, add_neg_eq_zero, hdivOf_eq]
      rw [hdiv_indep b a1 v (placeEquiv hkL ⟨w0 v, inferInstance⟩) 1
        (Subtype.ext ((hplace_val _).trans (hw0_comap v))) (by ext z; rfl)]
      rw [map_one, Equiv.Perm.coe_one, id_eq, hb_diag v a1,
        valOrdAt_spec (hγL_pos v) (hγL_lt1 v) (hval_L v (TcV.ev t (w a1)))]
      exact ordAt_eq_ord hkL ⟨w0 v, inferInstance⟩ (TcV.ev t (w a1))
    have hord_k0 : valOrdAt (γL v) ((k.val v).val.val a1 a1) = 0 := by
      have hi := hdiv_indep k a1 v (placeEquiv hkL ⟨w0 v, inferInstance⟩) 1
        (Subtype.ext ((hplace_val _).trans (hw0_comap v))) (by ext z; rfl)
      rw [map_one, Equiv.Perm.coe_one, id_eq] at hi
      exact hi.symm.trans ((hdivOf_eq k a1 _).symm.trans hdiv0)
    obtain ⟨mk, hmk⟩ := hval_zpow k v a1
    have hmk0 : mk = 0 := (valOrdAt_spec (hγL_pos v) (hγL_lt1 v) hmk).symm.trans hord_k0
    have hv1 : Valued.v ((k.val v).val.val a1 a1) = 1 := by rw [hmk, hmk0, zpow_zero]
    have hinv_eq : (k.val v).val.inv a1 a1 = ((k.val v).val.val a1 a1)⁻¹ := by
      have hm := congrArg (fun M : Matrix (Fin n) (Fin n) (E v) => M a1 a1) (k.val v).val.val_inv
      rw [hk_T, TcV.T, Matrix.diagonal_mul, Matrix.one_apply_eq] at hm
      exact eq_inv_of_mul_eq_one_right (by rwa [hk_T, TcV.T, Matrix.diagonal_apply_eq])
    exact ⟨hv1.le, by change Valued.v ((k.val v).val.inv a1 a1) ≤ 1; rw [hinv_eq, map_inv₀, hv1, inv_one]⟩
  · have hinv_diag : (k.val v).val.inv = Matrix.diagonal fun i => (TcV.ev tk (w i))⁻¹.val :=
      diag_inv_eq_diagonal (k.val v).val (fun i => TcV.ev tk (w i)) hk_T
    exact ⟨by rw [hk_T, TcV.T, Matrix.diagonal_apply_ne _ hab]; exact (O v).zero_mem,
           by rw [hinv_diag, Matrix.diagonal_apply_ne _ hab]; exact (O v).zero_mem⟩

private lemma center_step7_decomp_aux {p n r : ℕ} [Fact p.Prime]
    {F kF kL : Type} [Field F] [Field kF] [Field kL]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra kF F] [Algebra (RatFunc kF) F]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion)
      (cdMat (j v).val (j v).inv) q = 0)
    (hH : let inc := fun v (x : AlgebraicClosure F) =>
            (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
          let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
            (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
            (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
          let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
            ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
          ∀ v g, g ∈ H v ↔
            (∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion) (cdMat g.val g.inv) q = 0) ∧
            (j v).inv * g.val * (j v).val ∈ lc v)
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkL : IsGlobalFunctionField kL L)
    [CharP (AlgebraicClosure F) p]
    (hcharE : ∀ v, CharP (V v).valuation.Completion p)
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ lc v)
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (hσL_eq : ∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (gL : L ≃ₐ[F] L),
      (∀ x : L, g x.val = (gL x).val) → σ g = σL gL)
    (w0 : ∀ v : {v : ValuationSubring F // IsDiscreteValuationRing v}, ValuationSubring L)
    [∀ v, IsDiscreteValuationRing (w0 v)]
    (hw0_comap : ∀ v, (w0 v).comap (algebraMap F L) = v.val)
    (γL : ∀ v, (V v).ValueGroup)
    (hγL_pos : ∀ v, 0 < γL v) (hγL_lt1 : ∀ v, γL v < 1)
    (hval_L : ∀ v (x : Lˣ),
      Valued.v ((UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom) x.val.val) =
      γL v ^ LB4Liuxiv.DiscreteValuationOrder.ord (w0 v).valuation x)
    (placeToF : GlobalFunctionFieldPlace kL L → {v : ValuationSubring F // IsDiscreteValuationRing v})
    (hplace_val : ∀ wP, (placeToF wP).val = wP.valSubring.comap (algebraMap F L))
    (divFun : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
      Fin n → GlobalFunctionFieldPlace kL L → ℤ)
    (divOf : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
      Fin n → (GlobalFunctionFieldPlace kL L →₀ ℤ))
    (hdivOf_eq : ∀ a i wP, divOf a i wP = divFun a i wP)
    (hdiv_indep : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      (i : Fin n) (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) (wP : GlobalFunctionFieldPlace kL L)
      (g : L ≃ₐ[F] L), placeToF wP = v → (w0 v).comap g.toRingHom = wP.valSubring →
      divFun a i wP = valOrdAt (γL v) ((a.val v).val.val (σL g i) (σL g i)))
    (hval_zpow : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      v (i : Fin n), ∃ m : ℤ, Valued.v ((a.val v).val.val i i) = γL v ^ m)
    (hdiv_mul : ∀ a b i, divOf (a * b) i = divOf a i + divOf b i)
    (hdiv_inv : ∀ a i, divOf a⁻¹ i = -divOf a i)
    (a r0 : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
    (t : Fin r → Lˣ)
    (ht_gal : ∀ (g : L ≃ₐ[F] L) (i : Fin n), g (TcV.ev t (w i)).val = (TcV.ev t (w (σL g i))).val)
    (ht_D : ∀ d' ∈ D, TcV.ev t d'.1 = 1)
    (ht_div : ∀ i : Fin n, divOf (a * r0⁻¹) i = divisor hkL (diagonalUnitsEmbedding hkL (TcV.ev t (w i)))) :
    let B := AlgebraicClosure F
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let incR : ∀ v : P, B →+* E v := fun v =>
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
    let tw := fun (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => incR v (y a b)) * (j v).inv
    ∃ (b k : Subgroup.center A), rat b.val ∧ (∀ v, k.val v ∈ K v) ∧ a = b * k * r0 := by
  classical
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let O := fun v : P => (Valued.v (R := E v)).valuationSubring
  let incR : ∀ v : P, B →+* E v := fun v =>
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let y : Matrix (Fin n) (Fin n) B := Matrix.diagonal fun i => (TcV.ev t (w i)).val.val
  let tE : ∀ v : P, Fin r → (E v)ˣ := fun v l =>
    Units.map ((incR v).comp L.val.toRingHom).toMonoidHom (t l)
  let uE : ∀ v : P, (Matrix (Fin n) (Fin n) (E v))ˣ := fun v =>
    ⟨TcV.T w (tE v), TcV.T w (fun l => (tE v l)⁻¹),
     by rw [TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
        rw [show (fun i => (TcV.ev (tE v) (w i)).val * (TcV.ev (fun l => (tE v l)⁻¹) (w i)).val) = 1 from
          funext fun i => by rw [tcV_ev_inv]; exact Units.mul_inv _]
        exact Matrix.diagonal_one,
     by rw [TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
        rw [show (fun i => (TcV.ev (fun l => (tE v l)⁻¹) (w i)).val * (TcV.ev (tE v) (w i)).val) = 1 from
          funext fun i => by rw [tcV_ev_inv]; exact Units.inv_mul _]
        exact Matrix.diagonal_one⟩
  obtain ⟨hy_sep, hy_fix, htE_D, hconj_uE, huE_H⟩ :=
    rat_torus_build_aux (p := p) d σ V hS hmd j H hj hH L σL hσL_eq t ht_gal ht_D hcharE
  have huE_ev : ∀ᶠ v : P in Filter.cofinite, (⟨uE v, huE_H v⟩ : H v) ∈ K v := by
    have hbad : (⋃ i : Fin n,
        {wP : GlobalFunctionFieldPlace kL L | wP ∈ (divisor hkL (diagonalUnitsEmbedding hkL (TcV.ev t (w i)))).support}).Finite :=
      Set.finite_iUnion fun i => Finset.finite_toSet _
    have hbadP : (placeToF '' (⋃ i : Fin n,
        {wP : GlobalFunctionFieldPlace kL L | wP ∈ (divisor hkL (diagonalUnitsEmbedding hkL (TcV.ev t (w i)))).support})).Finite :=
      hbad.image placeToF
    refine Filter.eventually_cofinite.mpr (hbadP.subset fun v hv => ?_)
    by_contra hnot; apply hv
    refine (hK v ⟨uE v, huE_H v⟩).mpr fun a1 b1 => ?_
    by_cases hab : a1 = b1
    · subst hab
      have hord0 : LB4Liuxiv.DiscreteValuationOrder.ord (w0 v).valuation (TcV.ev t (w a1)) = 0 := by
        by_contra hne
        let wP0 : GlobalFunctionFieldPlace kL L := placeEquiv hkL ⟨w0 v, inferInstance⟩
        apply hnot
        refine ⟨wP0, Set.mem_iUnion.mpr ⟨a1, Finsupp.mem_support_iff.mpr ?_⟩,
          Subtype.ext ((hplace_val wP0).trans (hw0_comap v))⟩
        rw [← ordAt_eq_ord hkL ⟨w0 v, inferInstance⟩ (TcV.ev t (w a1))] at hne
        exact hne
      simp only [uE, TcV.T, Matrix.diagonal_apply_eq]
      have htE_ev : TcV.ev (tE v) (w a1) =
          Units.map ((incR v).comp L.val.toRingHom).toMonoidHom (TcV.ev t (w a1)) := by
        unfold TcV.ev; simp [tE, map_prod, map_zpow]
      constructor
      · rw [htE_ev]
        change Valued.v (incR v (TcV.ev t (w a1)).val.val) ≤ 1
        rw [hval_L v (TcV.ev t (w a1)), hord0, zpow_zero]
      · rw [tcV_ev_inv, htE_ev, ← map_inv]
        change Valued.v (incR v (TcV.ev t (w a1))⁻¹.val.val) ≤ 1
        rw [hval_L v (TcV.ev t (w a1))⁻¹, LB4Liuxiv.DiscreteValuationOrder.ord_inv, hord0, neg_zero, zpow_zero]
    · exact ⟨by rw [show (uE v).val a1 b1 = 0 from Matrix.diagonal_apply_ne _ hab]; exact (O v).zero_mem,
             by rw [show (uE v).inv a1 b1 = 0 from Matrix.diagonal_apply_ne _ hab]; exact (O v).zero_mem⟩
  let bA : A := ⟨fun v => ⟨uE v, huE_H v⟩, huE_ev⟩
  have hb_cent : bA ∈ Subgroup.center A := Subgroup.mem_center_iff.mpr fun x =>
    DFunLike.ext _ _ fun v => Subtype.ext (Units.ext (by
      haveI := hcharE v
      exact (central_torus_comm_of_eqs p n r hS hmd ((hH v (x v).val).mp (x v).property).1 (htE_D v)).eq))
  let b : Subgroup.center A := ⟨bA, hb_cent⟩
  let k : Subgroup.center A := a * r0⁻¹ * b⁻¹
  have hb_diag : ∀ v (a1 : Fin n), (b.val v).val.val a1 a1 = incR v (TcV.ev t (w a1)).val.val :=
    fun v a1 => by
      have hd : (b.val v).val.val a1 a1 = (TcV.ev (tE v) (w a1)).val := Matrix.diagonal_apply_eq _ _
      have htE_ev : TcV.ev (tE v) (w a1) =
          Units.map ((incR v).comp L.val.toRingHom).toMonoidHom (TcV.ev t (w a1)) := by
        unfold TcV.ev; simp [tE, map_prod, map_zpow]
      rw [hd, htE_ev]; rfl
  have hk_K : ∀ v : P, k.val v ∈ K v := fun v =>
    center_step7_hk_K_aux d σ V H K hK L hkL hZ_loc σL w0 hw0_comap γL hγL_pos hγL_lt1
      hval_L placeToF hplace_val divFun divOf hdivOf_eq hdiv_indep hval_zpow hdiv_mul hdiv_inv
      a r0 b t ht_div hb_diag v
  have hcomm : ∀ x y : Subgroup.center A, x * y = y * x := fun x y =>
    Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val)
  have hbk_eq : b * k * r0 = a := by
    rw [hcomm b k]
    have h1 : k * b = a * r0⁻¹ := by
      dsimp only [k]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [h1, mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨b, k, ⟨y, hy_sep, hy_fix, fun v => (hconj_uE v).symm⟩, hk_K, hbk_eq.symm⟩

private lemma center_step7_cosets_aux {p n r s : ℕ} [Fact p.Prime]
    {F kF kL : Type} [Field F] [Field kF] [Field kL]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra kF F] [Algebra (RatFunc kF) F]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion)
      (cdMat (j v).val (j v).inv) q = 0)
    (hH : let inc := fun v (x : AlgebraicClosure F) =>
            (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
          let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
            (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
            (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
          let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
            ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
          ∀ v g, g ∈ H v ↔
            (∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion) (cdMat g.val g.inv) q = 0) ∧
            (j v).inv * g.val * (j v).val ∈ lc v)
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkF : IsGlobalFunctionField kF F) (hkL : IsGlobalFunctionField kL L) (dKL : ℕ)
    [CharP (AlgebraicClosure F) p]
    (hcharE : ∀ v, CharP (V v).valuation.Completion p)
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ lc v)
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (hσL_eq : ∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (gL : L ≃ₐ[F] L),
      (∀ x : L, g x.val = (gL x).val) → σ g = σL gL)
    (w0 : ∀ v : {v : ValuationSubring F // IsDiscreteValuationRing v}, ValuationSubring L)
    [∀ v, IsDiscreteValuationRing (w0 v)]
    (hw0_comap : ∀ v, (w0 v).comap (algebraMap F L) = v.val)
    (γL : ∀ v, (V v).ValueGroup)
    (hγL_pos : ∀ v, 0 < γL v) (hγL_lt1 : ∀ v, γL v < 1)
    (hval_L : ∀ v (x : Lˣ),
      Valued.v ((UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom) x.val.val) =
      γL v ^ LB4Liuxiv.DiscreteValuationOrder.ord (w0 v).valuation x)
    (placeToF : GlobalFunctionFieldPlace kL L → {v : ValuationSubring F // IsDiscreteValuationRing v})
    (hplace_val : ∀ wP, (placeToF wP).val = wP.valSubring.comap (algebraMap F L))
    (divFun : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
      Fin n → GlobalFunctionFieldPlace kL L → ℤ)
    (divOf : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
      Fin n → (GlobalFunctionFieldPlace kL L →₀ ℤ))
    (hdivOf_eq : ∀ a i wP, divOf a i wP = divFun a i wP)
    (hdiv_indep : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      (i : Fin n) (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) (wP : GlobalFunctionFieldPlace kL L)
      (g : L ≃ₐ[F] L), placeToF wP = v → (w0 v).comap g.toRingHom = wP.valSubring →
      divFun a i wP = valOrdAt (γL v) ((a.val v).val.val (σL g i) (σL g i)))
    (hval_zpow : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      v (i : Fin n), ∃ m : ℤ, Valued.v ((a.val v).val.val i i) = γL v ^ m)
    (hdiv_one : ∀ i, divOf 1 i = 0)
    (hdiv_mul : ∀ a b i, divOf (a * b) i = divOf a i + divOf b i)
    (hdiv_inv : ∀ a i, divOf a⁻¹ i = -divOf a i)
    (hdiv_rel : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      (e : Fin n → ℤ),
      (∑ i : Fin n, e i • w i) ∈ AddSubgroup.closure ((fun d' => d'.1) '' (D : Set (TcV.X r × TcV.X r))) →
      ∑ i : Fin n, e i • divOf a i = 0)
    (hdiv_gal : ∀ (a : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))
      (g : L ≃ₐ[F] L) (i : Fin n) (wP : GlobalFunctionFieldPlace kL L),
      letI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
      let wg := wP.valSubring.comap g.toRingHom
      letI : IsDiscreteValuationRing wg := dvr_comap_ringEquiv wP.valSubring g.toRingEquiv
      divOf a (σL g i) wP = divOf a i (placeEquiv hkL ⟨wg, inferInstance⟩))
    (O_orb : Fin s → Finset (Fin n))
    (degFull : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →*
      Multiplicative (Fin s → ℤ))
    (hO_ne : ∀ α, (O_orb α).Nonempty)
    (hO_cover : ∀ i : Fin n, ∃ α : Fin s, i ∈ O_orb α)
    (hweighted_eq : ∀ a α i, i ∈ O_orb α →
      ((O_orb α).card : ℤ) * (dKL : ℤ) * LB4Liuxiv.FunctionFieldIdeleDegree.weighted (divOf a i) =
      (Fintype.card (L ≃ₐ[F] L) : ℤ) * Multiplicative.toAdd (degFull a.val) α)
    (hdKL_pos : 0 < dKL) :
    let B := AlgebraicClosure F
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let incR : ∀ v : P, B →+* E v := fun v =>
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
    let tw := fun (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => incR v (y a b)) * (j v).inv
    ∃ S_rep : Finset (Subgroup.center A),
      (∀ c ∈ S_rep, degFull c.val = 1) ∧
      (∀ a : Subgroup.center A, degFull a.val = 1 →
        ∃ (b : Subgroup.center A) (r0 : Subgroup.center A) (k : Subgroup.center A),
          r0 ∈ S_rep ∧ rat b.val ∧ (∀ v, k.val v ∈ K v) ∧ a = b * k * r0) := by
  classical
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let O := fun v : P => (Valued.v (R := E v)).valuationSubring
  let incR : ∀ v : P, B →+* E v := fun v =>
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let kerSub := {a : Subgroup.center A // degFull a.val = 1}
  letI : CommGroup kerSub :=
    { mul := fun x y => ⟨x.val * y.val, by simp [map_mul, x.property, y.property]⟩
      one := ⟨1, map_one _⟩
      inv := fun x => ⟨x.val⁻¹, by simp [map_inv, x.property]⟩
      mul_assoc := fun x y z => Subtype.ext (mul_assoc _ _ _)
      one_mul := fun x => Subtype.ext (one_mul _)
      mul_one := fun x => Subtype.ext (mul_one _)
      inv_mul_cancel := fun x => Subtype.ext (inv_mul_cancel _)
      mul_comm := fun x y => Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp y.val.property x.val.val)) }
  obtain ⟨S_rep0, hS_rep0⟩ := finite_cosets_from_divisors hkL σL w D hmd.2.2.2.1
    (fun x : kerSub => divOf x.val) (fun i => hdiv_one i)
    (fun x y i => hdiv_mul x.val y.val i) (fun x i => hdiv_inv x.val i)
    (fun x i => by
      obtain ⟨α, hα⟩ := hO_cover i
      have h := hweighted_eq x.val α i hα
      rw [show Multiplicative.toAdd (degFull x.val.val) α = 0 by rw [x.property]; rfl, mul_zero] at h
      have h1 : (0 : ℤ) < (O_orb α).card := by exact_mod_cast (hO_ne α).card_pos
      have h2 : (0 : ℤ) < dKL := by exact_mod_cast hdKL_pos
      exact (mul_eq_zero.mp h).resolve_left (mul_pos h1 h2).ne')
    (fun x e he => hdiv_rel x.val e he) (fun x g i wP => hdiv_gal x.val g i wP)
  let S_rep : Finset (Subgroup.center A) := S_rep0.image Subtype.val
  refine ⟨S_rep, ?_, ?_⟩
  · rintro c hc; obtain ⟨c0, _, rfl⟩ := Finset.mem_image.mp hc; exact c0.property
  · intro a ha
    obtain ⟨r0, hr0_mem, t, ht_gal, ht_D, ht_div⟩ := hS_rep0 ⟨a, ha⟩
    have hstep := center_step7_decomp_aux (p := p) (kF := kF) d σ V hS hmd j H K hj hH hK L hkL hcharE hZ_loc
      σL hσL_eq w0 hw0_comap γL hγL_pos hγL_lt1 hval_L placeToF hplace_val
      divFun divOf hdivOf_eq hdiv_indep hval_zpow hdiv_mul hdiv_inv a r0.val t ht_gal ht_D ht_div
    rcases hstep with ⟨b, k, hrat, hk_K, haeq⟩
    exact ⟨b, r0.val, k, Finset.mem_image.mpr ⟨r0, hr0_mem, rfl⟩, hrat, hk_K, haeq⟩

private lemma center_step34_aux {p n r : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [CharP (AlgebraicClosure F) p]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u v => h (x.val (σ h⁻¹ u) (σ h⁻¹ v))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (hL_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1)
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ lc v)
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (hσL_def : ∀ gL : L ≃ₐ[F] L, σL gL = σ (AlgEquiv.liftNormal gL (AlgebraicClosure F)))
    (w0 : ∀ v : {v : ValuationSubring F // IsDiscreteValuationRing v}, ValuationSubring L)
    [∀ v, IsDiscreteValuationRing (w0 v)]
    (γL : ∀ v, (V v).ValueGroup)
    (hval_L : ∀ v (x : Lˣ),
      Valued.v ((UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom) x.val.val) =
      γL v ^ LB4Liuxiv.DiscreteValuationOrder.ord (w0 v).valuation x) :
    let B := AlgebraicClosure F
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let incR : ∀ v : P, B →+* (V v).valuation.Completion := fun v =>
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    (∀ (a : Subgroup.center A) (v : P) (i j0 : Fin n),
      (a.val v).val.val i j0 ∈ closure (incR v '' (L : Set B)) ∧
      (a.val v).val.inv i j0 ∈ closure (incR v '' (L : Set B))) ∧
    (∀ (a : Subgroup.center A) (v : P) (i j0 : Fin n),
      w i - w j0 ∈ qSat D →
      Valued.v ((a.val v).val.val j0 j0) = Valued.v ((a.val v).val.val i i)) ∧
    (∀ (a : Subgroup.center A) (v : P) (gL : L ≃ₐ[F] L) (i : Fin n),
      (w0 v).comap gL.toRingHom = w0 v →
      Valued.v ((a.val v).val.val (σL gL i) (σL gL i)) = Valued.v ((a.val v).val.val i i)) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let incR : ∀ v : P, B →+* E v := fun v =>
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  obtain ⟨t1, ht1⟩ := d1_is_diagonal (p := p) hmd d σ hcoc
  have hdiag_L : ∀ y : Matrix (Fin n) (Fin n) B,
      (∀ i j, IsSeparable F (y i j)) → (∀ g, tw g y = y) → ∀ i : Fin n, y i i ∈ L :=
    fun y hsep hfix i => mem_L_of_fix (hsep i i) fun h hh => by
      have ⟨hσh, hdh⟩ := hL_fix h hh
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i i) (hfix h)
      change ((d h).val.val * (Matrix.of fun a b => h (y (σ h⁻¹ a) (σ h⁻¹ b))) * (d h).val.inv) i i = y i i at h1
      have hinv1 : (d 1).val.inv = Matrix.diagonal fun k => (TcV.ev t1 (w k))⁻¹.val :=
        diag_inv_eq_diagonal (d 1).val (fun k => TcV.ev t1 (w k)) ht1
      rw [hdh, show σ h⁻¹ = 1 by rw [map_inv, hσh, inv_one], ht1, hinv1] at h1
      simp only [TcV.T, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
        Equiv.Perm.coe_one, id_eq] at h1
      have hcan : (TcV.ev t1 (w i)).val * h (y i i) * (TcV.ev t1 (w i))⁻¹.val = h (y i i) := by
        rw [mul_comm _ (h (y i i)), mul_assoc, Units.mul_inv, mul_one]
      exact hcan.symm.trans h1
  have hZC_L : ∀ (a : Subgroup.center A) (v : P) (i j0 : Fin n),
      (a.val v).val.val i j0 ∈ closure (incR v '' (L : Set B)) ∧
      (a.val v).val.inv i j0 ∈ closure (incR v '' (L : Set B)) := by
    have hval_in : ∀ (a : Subgroup.center A) (v : P) (i j0 : Fin n),
        (a.val v).val.val i j0 ∈ closure (incR v '' (L : Set B)) := fun a v i j0 => by
      obtain ⟨t0, ha_T, _, ha_lc⟩ := hZ_loc a v
      by_cases hij : i = j0
      · subst hij
        have hproj : Continuous (fun M : Matrix (Fin n) (Fin n) (E v) => M i i) :=
          (continuous_apply i).comp (continuous_apply i)
        have hmem := image_closure_subset_closure_image hproj ⟨(a.val v).val.val, ha_lc, rfl⟩
        refine closure_mono ?_ hmem
        rintro _ ⟨M, ⟨y, hsep, hfix, hM⟩, rfl⟩
        exact ⟨y i i, hdiag_L y hsep hfix i, (hM i i).symm⟩
      · rw [ha_T, TcV.T, Matrix.diagonal_apply_ne _ hij]
        exact subset_closure ⟨0, L.zero_mem, map_zero (incR v)⟩
    intro a v i j0
    exact ⟨hval_in a v i j0, hval_in a⁻¹ v i j0⟩
  let blk : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j0 => w i - w j0 ∈ qSat D
  have hblk_mem : ∀ i j0, j0 ∈ blk i ↔ w i - w j0 ∈ qSat D := fun i j0 => by simp [blk]
  have hblk_ne : ∀ i, (blk i).Nonempty := fun i => ⟨i, (hblk_mem i i).mpr (by simp)⟩
  have hblk_inv : ∀ (g : Γ) (i j0 : Fin n), σ g j0 ∈ blk (σ g i) ↔ j0 ∈ blk i := fun g i j0 => by
    rw [hblk_mem, hblk_mem]; constructor
    · intro h; simpa [show σ g⁻¹ (σ g i) = i by simp, show σ g⁻¹ (σ g j0) = j0 by simp] using
        sigma_preserves_qSat p n r F hS hmd σ hσ_G g⁻¹ h
    · exact sigma_preserves_qSat p n r F hS hmd σ hσ_G g
  have hblk_eq : ∀ i j0, j0 ∈ blk i → blk j0 = blk i := fun i j0 hij => by
    ext k; rw [hblk_mem, hblk_mem]; constructor
    · intro h; simpa [sub_add_sub_cancel] using (qSat D).add_mem ((hblk_mem i j0).mp hij) h
    · intro h; simpa [sub_sub_sub_cancel_left] using (qSat D).sub_mem h ((hblk_mem i j0).mp hij)
  have hblk_det_gal : ∀ (y : Matrix (Fin n) (Fin n) B),
      (∀ g, tw g y = y) → ∀ (g : Γ) (i : Fin n),
      (y.submatrix (Subtype.val : blk (σ g i) → Fin n) Subtype.val).det =
      g ((y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det) :=
    fun y hfix g i => block_det_gal_aux (p := p) d σ hS hmd blk hblk_mem hblk_inv hblk_eq y hfix g i
  have hval_blk : ∀ (a : Subgroup.center A) (v : P) (i j0 : Fin n),
      w i - w j0 ∈ qSat D →
      Valued.v ((a.val v).val.val j0 j0) = Valued.v ((a.val v).val.val i i) := fun a v i j0 hq => by
    obtain ⟨t0, ha_T, ht0_D, _⟩ := hZ_loc a v
    exact val_blk_eq_aux w D (a.val v).val.val t0 ha_T ht0_D hq
  have hval_stab : ∀ (a : Subgroup.center A) (v : P) (gL : L ≃ₐ[F] L) (i : Fin n),
      (w0 v).comap gL.toRingHom = w0 v →
      Valued.v ((a.val v).val.val (σL gL i) (σL gL i)) = Valued.v ((a.val v).val.val i i) :=
    fun a v gL i hgL => by
      obtain ⟨t0, ha_T, _, ha_lc⟩ := hZ_loc a v
      let gB : Γ := AlgEquiv.liftNormal gL B
      have hcard_blk : (blk (σ gB i)).card = (blk i).card :=
        Finset.card_bij (fun j0 _ => σ gB⁻¹ j0)
          (fun j0 hj0 => (hblk_inv gB i (σ gB⁻¹ j0)).mp (by simpa [show σ gB (σ gB⁻¹ j0) = j0 by simp] using hj0))
          (fun _ _ _ _ h => (σ gB⁻¹).injective h)
          (fun j0 hj0 => ⟨σ gB j0, (hblk_inv gB i j0).mpr hj0, by simp⟩)
      rw [hσL_def gL]
      exact val_stab_aux w blk hblk_ne L (w0 v) (incR v) (γL v) (hval_L v)
        (a.val v).val.val t0 ha_T (fun i0 j0 hj0 => hval_blk a v i0 j0 ((hblk_mem i0 j0).mp hj0))
        (fun y => (∀ a0 b0, IsSeparable F (y a0 b0)) ∧ ∀ g, tw g y = y)
        (closure_mono (by rintro M ⟨y, hsep, hfix, hM⟩; exact ⟨y, ⟨hsep, hfix⟩, hM⟩) ha_lc)
        (fun _ h => h.1) gL hgL gB (fun x => AlgEquiv.liftNormal_commutes gL B x)
        i (σ gB i) hcard_blk
        (fun y ⟨hsep, hfix⟩ => by
          have hdet_sep : IsSeparable F (y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det := by
            have hmem : (y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det ∈ separableClosure F B := by
              rw [Matrix.det_apply]
              let sc : Subfield B := (separableClosure F B).toSubfield
              exact sc.sum_mem fun τ _ => by
                have hsc : ((Equiv.Perm.sign τ : ℤ) : B) ∈ sc := by
                  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
                  · simp [h, sc.one_mem]
                  · simp [h, sc.neg_mem sc.one_mem]
                simpa [Units.smul_def, zsmul_eq_mul] using
                  sc.mul_mem hsc (sc.prod_mem fun l _ => mem_separableClosure_iff.mpr (hsep _ _))
            exact mem_separableClosure_iff.mp hmem
          exact mem_L_of_fix hdet_sep fun h hh => by
            have h1 := hblk_det_gal y hfix h i
            have hσ1 : σ h = 1 := (hL_fix h hh).1
            rw [hσ1] at h1
            simp only [Equiv.Perm.coe_one, id_eq] at h1
            exact h1.symm)
        (fun y ⟨_, hfix⟩ => hblk_det_gal y hfix gB i)
  exact ⟨hZC_L, hval_blk, hval_stab⟩

private lemma center_char_aux (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (ZMod p)) F]
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F)) :
    CharP (AlgebraicClosure F) p ∧
    (∀ v, CharP (V v).valuation.Completion p) := by
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let incR : ∀ v : P, B →+* E v := fun v =>
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  have hcharF : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  have hcharB : CharP B p := charP_of_injective_algebraMap (algebraMap F B).injective p
  have hcharE : ∀ v : P, CharP (E v) p := fun v =>
    let f : F →+* E v := (incR v).comp (algebraMap F B)
    let : Algebra F (E v) := f.toAlgebra
    charP_of_injective_algebraMap
      ((UniformSpace.Completion.coe_injective (WithVal (V v).valuation)).comp
        ((WithVal.equiv (V v).valuation).symm.injective.comp (algebraMap F B).injective)) p
  exact ⟨hcharB, hcharE⟩

private lemma center_sigmaL_aux {n : ℕ} {F : Type} [Field F]
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (hL_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1) :
    ∃ σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n),
      (∀ gL : L ≃ₐ[F] L, σL gL = σ (AlgEquiv.liftNormal gL (AlgebraicClosure F))) ∧
      (∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (gL : L ≃ₐ[F] L),
        (∀ x : L, g x.val = (gL x).val) → σ g = σL gL) := by
  let B := AlgebraicClosure F
  let σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n) :=
    { toFun := fun gL => σ (AlgEquiv.liftNormal gL B)
      map_one' := by
        have hmem : AlgEquiv.liftNormal (1 : L ≃ₐ[F] L) B ∈ L.fixingSubgroup := fun ⟨x, hx⟩ =>
          AlgEquiv.liftNormal_commutes (1 : L ≃ₐ[F] L) B ⟨x, hx⟩
        exact hL_fix _ hmem
      map_mul' := fun g1 g2 => by
        have hmem : (AlgEquiv.liftNormal g1 B * AlgEquiv.liftNormal g2 B)⁻¹ *
            AlgEquiv.liftNormal (g1 * g2) B ∈ L.fixingSubgroup := fun ⟨x, hx⟩ => by
          change (AlgEquiv.liftNormal g1 B * AlgEquiv.liftNormal g2 B)⁻¹
            (AlgEquiv.liftNormal (g1 * g2) B (algebraMap (↥L) B ⟨x, hx⟩)) = x
          rw [AlgEquiv.liftNormal_commutes (g1 * g2) B ⟨x, hx⟩]
          apply (AlgEquiv.liftNormal g1 B * AlgEquiv.liftNormal g2 B).injective
          change (AlgEquiv.liftNormal g1 B * AlgEquiv.liftNormal g2 B)
            ((AlgEquiv.liftNormal g1 B * AlgEquiv.liftNormal g2 B).symm _) = _
          rw [AlgEquiv.apply_symm_apply]
          change (g1 (g2 ⟨x, hx⟩)).val =
            AlgEquiv.liftNormal g1 B (AlgEquiv.liftNormal g2 B (algebraMap (↥L) B ⟨x, hx⟩))
          rw [AlgEquiv.liftNormal_commutes g2 B ⟨x, hx⟩,
            AlgEquiv.liftNormal_commutes g1 B (g2 ⟨x, hx⟩)]; rfl
        have h1 := hL_fix _ hmem
        rw [map_mul, map_inv, inv_mul_eq_one] at h1
        rw [← h1, map_mul] }
  have hσL_eq : ∀ (g : B ≃ₐ[F] B) (gL : L ≃ₐ[F] L),
      (∀ x : L, g x.val = (gL x).val) → σ g = σL gL := fun g gL he => by
    have hmem : (AlgEquiv.liftNormal gL B)⁻¹ * g ∈ L.fixingSubgroup := fun ⟨x, hx⟩ => by
      change (AlgEquiv.liftNormal gL B)⁻¹ (g x) = x
      rw [he ⟨x, hx⟩]
      apply (AlgEquiv.liftNormal gL B).injective
      change (AlgEquiv.liftNormal gL B) ((AlgEquiv.liftNormal gL B).symm (gL ⟨x, hx⟩).val) = _
      rw [AlgEquiv.apply_symm_apply]
      exact (AlgEquiv.liftNormal_commutes gL B ⟨x, hx⟩).symm
    have h1 := hL_fix _ hmem
    rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1.symm
  exact ⟨σL, fun _ => rfl, hσL_eq⟩

private lemma center_dKL_pos_aux {kF kL : Type} [Field kF] [Field kL] [Algebra kF kL]
    (hfinF : Finite kF) (hfinL : Finite kL) : 0 < Module.finrank kF kL := by
  have : FiniteDimensional kF kL := Module.Finite.of_finite
  exact Module.finrank_pos (R := kF) (M := kL)

private lemma center_after_sigmaL_aux {p n r s : ℕ} [Fact p.Prime]
    {F kF kL : Type} [Field F] [Field kF] [Field kL]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra kF F] [Algebra (RatFunc kF) F]
    [CharP (AlgebraicClosure F) p]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u v => h (x.val (σ h⁻¹ u) (σ h⁻¹ v))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (hcomap : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion)
      (cdMat (j v).val (j v).inv) q = 0)
    (hH : let inc := fun v (x : AlgebraicClosure F) =>
            (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
          let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
            (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
            (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
          let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
            ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
          ∀ v g, g ∈ H v ↔
            (∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion) (cdMat g.val g.inv) q = 0) ∧
            (j v).inv * g.val * (j v).val ∈ lc v)
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    [Algebra kF L] [Algebra kL L] [Algebra (RatFunc kL) L] [Algebra kF kL]
    (hST_eq : ∀ (a : kF) (b : kL) (x : ↥L),
      (algebraMap kL ↥L) ((algebraMap kF kL) a * b) * x =
        (algebraMap F ↥L) ((algebraMap kF F) a) * ((algebraMap kL ↥L) b * x))
    (hkF : IsGlobalFunctionField kF F) (hkL : IsGlobalFunctionField kL L)
    (hcharE : ∀ v, CharP (V v).valuation.Completion p)
    (hL_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1)
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ lc v)
    (O_orb : Fin s → Finset (Fin n))
    (χ : ∀ (α : Fin s) (v), H v →* ((V v).valuation.Completion)ˣ)
    (γ : ∀ v, (V v).ValueGroup)
    (degFull : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →*
      Multiplicative (Fin s → ℤ))
    (hO_inv : ∀ α (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) i, σ g i ∈ O_orb α ↔ i ∈ O_orb α)
    (hO_ne : ∀ α, (O_orb α).Nonempty)
    (hO_cover : ∀ i : Fin n, ∃ α : Fin s, i ∈ O_orb α)
    (hO_trans : ∀ α i j, i ∈ O_orb α → j ∈ O_orb α →
      ∃ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, w (σ g i) - w j ∈ qSat D)
    (hγ_bd : ∀ v, 0 < γ v ∧ γ v < 1)
    (hval_F : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              ∀ v (y : Fˣ),
                Valued.v (inc v (algebraMap F (AlgebraicClosure F) y.val)) =
                haveI := v.property
                γ v ^ LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y)
    (hχ_T : ∀ α v t (h : H v), h.val.val = TcV.T w t → χ α v h = ∏ i ∈ O_orb α, TcV.ev t (w i))
    (hχ_val_zpow : ∀ α v (h : H v), ∃ m : ℤ, Valued.v (χ α v h).val = γ v ^ m)
    (hdeg_eq : ∀ x α, Multiplicative.toAdd (degFull x) α =
      ∑ᶠ v, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v)).val)
    (dKL : ℕ) (hdKL_eq : dKL = Module.finrank kF kL) (hdKL_pos : 0 < dKL)
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (hσL_def : ∀ gL : L ≃ₐ[F] L, σL gL = σ (AlgEquiv.liftNormal gL (AlgebraicClosure F)))
    (hσL_eq : ∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (gL : L ≃ₐ[F] L),
      (∀ x : L, g x.val = (gL x).val) → σ g = σL gL) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let O := fun v : P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
    let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => inc v (y a b)) * (j v).inv
    ∃ (C : ∀ v : P, Set (E v)) (S_rep : Finset (Subgroup.center A)),
      (∀ v, IsCompact (C v)) ∧
      (∀ v, C v ⊆ (O v : Set (E v))) ∧
      (∀ (a : Subgroup.center A), (∀ v, a.val v ∈ K v) →
        ∀ v i j, (a.val v).val.val i j ∈ C v ∧ (a.val v).val.inv i j ∈ C v) ∧
      (∀ c ∈ S_rep, degFull c.val = 1) ∧
      (∀ a : Subgroup.center A, degFull a.val = 1 →
        ∃ (b : Subgroup.center A) (r0 : Subgroup.center A) (k : Subgroup.center A),
          r0 ∈ S_rep ∧ rat b.val ∧ (∀ v, k.val v ∈ K v) ∧ a = b * k * r0) := by
  classical
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let O := fun v : P => (Valued.v (R := E v)).valuationSubring
  let incR : ∀ v : P, B →+* E v := fun v =>
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let w0 : ∀ v : P, ValuationSubring L := fun v => (V v).comap (algebraMap L B)
  have hw0_comap : ∀ v : P, (w0 v).comap (algebraMap F L) = v.val := fun v => by
    ext c; exact SetLike.ext_iff.mp (hcomap v) c
  have : ∀ v : P, IsDiscreteValuationRing (w0 v) := fun v =>
    haveI := v.property
    (dvr_and_prime_of_comap (F := F) (L := L) v.val (w0 v) (hw0_comap v)).1
  have hstats_ex := fun v : P =>
    haveI := v.property
    galois_place_stats_ext hST_eq hkF hkL v (w0 v) (hw0_comap v)
  choose e_v f_v r_v he_pos hf_pos hr_pos hfund hv_comap_g hv_trans hv_fib hv_ord hv_deg using hstats_ex
  have hloc_ex := fun v : P =>
    haveI := v.property
    haveI := (dvr_and_prime_of_comap (F := F) (L := L) v.val (w0 v) (hw0_comap v)).1
    local_compact_and_ord_L (p := p) L v (V v) (hcomap v) (e_v v) (γ v) (hval_F v) (hv_ord v)
  choose γL hC_comp hC_sub hγL_pos hγL_lt1 hγL_pow hval_L hcl_val using hloc_ex
  let C : ∀ v : P, Set (E v) := fun v => (O v : Set (E v)) ∩ closure (incR v '' (L : Set B))
  obtain ⟨hZC_L, hval_blk, hval_stab⟩ :=
    center_step34_aux (p := p) d σ V hS hmd hσ_G hcoc H K L hL_fix hZ_loc σL hσL_def w0 γL hval_L
  have hZC : ∀ a : Subgroup.center A, (∀ v : P, a.val v ∈ K v) →
      ∀ v i j0, (a.val v).val.val i j0 ∈ C v ∧ (a.val v).val.inv i j0 ∈ C v := fun a ha v i j0 =>
    ⟨⟨((hK v (a.val v)).mp (ha v) i j0).1, (hZC_L a v i j0).1⟩,
     ⟨((hK v (a.val v)).mp (ha v) i j0).2, (hZC_L a v i j0).2⟩⟩
  let placeToF : GlobalFunctionFieldPlace kL L → P := fun wP =>
    ⟨wP.valSubring.comap (algebraMap F L), comap_isDVR_of_place (p := p) hkF hkL wP⟩
  have hval_zpow : ∀ (a : Subgroup.center A) (v : P) (i : Fin n),
      ∃ m : ℤ, Valued.v ((a.val v).val.val i i) = γL v ^ m := fun a v i => by
    obtain ⟨t0, ha_T, _, _⟩ := hZ_loc a v
    refine hcl_val v _ (hZC_L a v i i).1 ?_
    rw [ha_T, TcV.T, Matrix.diagonal_apply_eq]; exact (TcV.ev t0 (w i)).ne_zero
  obtain ⟨divFun, divOf, gOfPlace, hdivOf_eq, hdivFun_eq, hdiv_indep,
      hdiv_one, hdiv_mul, hdiv_inv, hdiv_rel, hdiv_gal⟩ :=
    center_step5_div_aux (p := p) (kF := kF) d σ V hS hmd hσ_G H K hK L hkL hZ_loc
      σL w0 hw0_comap placeToF (fun _ => rfl) hv_trans γL hγL_pos hγL_lt1
      hval_zpow hval_stab hσL_def
  have hweighted_eq : ∀ (a : Subgroup.center A) (α : Fin s) (i : Fin n), i ∈ O_orb α →
      ((O_orb α).card : ℤ) * (dKL : ℤ) * LB4Liuxiv.FunctionFieldIdeleDegree.weighted (divOf a i) =
      (Fintype.card (L ≃ₐ[F] L) : ℤ) * Multiplicative.toAdd (degFull a.val) α :=
    fun a α i hi =>
      center_step6_weighted_aux (p := p) d σ V hS hmd hσ_G H K hK L hkF hkL dKL hZ_loc
        σL hσL_eq hσL_def w0 hw0_comap e_v f_v he_pos hv_comap_g hv_trans hv_fib (fun v wP hw => hdKL_eq ▸ hv_deg v wP hw)
        γL hγL_pos hγL_lt1 γ hγ_bd hγL_pow placeToF (fun _ => rfl)
        divFun divOf gOfPlace hdivOf_eq hdivFun_eq hdiv_indep hval_zpow hval_blk
        O_orb χ degFull hO_inv hO_trans hχ_T hχ_val_zpow hdeg_eq a α i hi
  obtain ⟨S_rep, hS1, hS2⟩ :=
    center_step7_cosets_aux (p := p) d σ V hS hmd j H K hj hH hK L hkF hkL dKL hcharE hZ_loc
      σL hσL_eq w0 hw0_comap γL hγL_pos hγL_lt1 hval_L placeToF (fun _ => rfl)
      divFun divOf hdivOf_eq hdiv_indep hval_zpow hdiv_one hdiv_mul hdiv_inv hdiv_rel hdiv_gal
      O_orb degFull hO_ne hO_cover hweighted_eq hdKL_pos
  exact ⟨C, S_rep, hC_comp, hC_sub, hZC, hS1, hS2⟩

/-- Global center decomposition theorem: combining `orbit_degFull`, `galois_place_stats`,
`local_compact_and_ord_L`, `d1_is_diagonal`, and `finite_cosets_from_divisors`, we obtain
compactness witness sets `C v ⊆ O v` containing all entries of `K_Z` AND finitely many
coset representatives `S_rep ⊆ ker(degFull)` such that every `a ∈ ker(degFull)` decomposes
as `a = b * k * r0` with `rat b.val`, `∀ v, k.val v ∈ K v`, and `r0 ∈ S_rep`. -/
lemma center_compact_and_finite_cosets (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u v => h (x.val (σ h⁻¹ u) (σ h⁻¹ v))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (hcomap : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion)
      (cdMat (j v).val (j v).inv) q = 0)
    (hH : let inc := fun v (x : AlgebraicClosure F) =>
            (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
          let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
            (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
            (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
          let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
            ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
          ∀ v g, g ∈ H v ↔
            (∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion) (cdMat g.val g.inv) q = 0) ∧
            (j v).inv * g.val * (j v).val ∈ lc v)
    (hK : let O := fun v => (Valued.v (R := (V v).valuation.Completion)).valuationSubring
          ∀ v (g : H v), g ∈ K v ↔
            ∀ a b : Fin n, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (hL_fix : ∀ g ∈ L.fixingSubgroup, σ g = 1 ∧ d g = d 1)
    (hZ_loc : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
                (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
                (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
              let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
                ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
              let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
              ∀ (a : Subgroup.center A) (v),
                ∃ t0 : Fin r → ((V v).valuation.Completion)ˣ,
                  (a.val v).val.val = TcV.T w t0 ∧
                  (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧
                  (a.val v).val.val ∈ lc v)
    {s : ℕ} (O_orb : Fin s → Finset (Fin n))
    (χ : ∀ (α : Fin s) (v), H v →* ((V v).valuation.Completion)ˣ)
    (γ : ∀ v, (V v).ValueGroup)
    (degFull : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →*
      Multiplicative (Fin s → ℤ))
    (hO_inv : ∀ α (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) i, σ g i ∈ O_orb α ↔ i ∈ O_orb α)
    (hO_ne : ∀ α, (O_orb α).Nonempty)
    (hO_cover : ∀ i : Fin n, ∃ α : Fin s, i ∈ O_orb α)
    (hO_trans : ∀ α i j, i ∈ O_orb α → j ∈ O_orb α →
      ∃ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, w (σ g i) - w j ∈ qSat D)
    (hγ_bd : ∀ v, 0 < γ v ∧ γ v < 1)
    (hval_F : let inc := fun v (x : AlgebraicClosure F) =>
                (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
              ∀ v (y : Fˣ),
                Valued.v (inc v (algebraMap F (AlgebraicClosure F) y.val)) =
                haveI := v.property
                γ v ^ LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y)
    (hχ_T : ∀ α v t (h : H v), h.val.val = TcV.T w t → χ α v h = ∏ i ∈ O_orb α, TcV.ev t (w i))
    (hχ_val_zpow : ∀ α v (h : H v), ∃ m : ℤ, Valued.v (χ α v h).val = γ v ^ m)
    (hdeg_eq : letI : Algebra (ZMod p) F :=
                 ((algebraMap (RatFunc (ZMod p)) F).comp
                   (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
               letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
               let hkF := isGlobalFunctionField_constSubfield p F
               ∀ x α, Multiplicative.toAdd (degFull x) α =
                 ∑ᶠ v, ((placeEquiv hkF v).degree : ℤ) * valOrdAt (γ v) (χ α v (x v)).val) :
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let O := fun v : P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
    let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => inc v (y a b)) * (j v).inv
    ∃ (C : ∀ v : P, Set (E v)) (S_rep : Finset (Subgroup.center A)),
      (∀ v, IsCompact (C v)) ∧
      (∀ v, C v ⊆ (O v : Set (E v))) ∧
      (∀ (a : Subgroup.center A), (∀ v, a.val v ∈ K v) →
        ∀ v i j, (a.val v).val.val i j ∈ C v ∧ (a.val v).val.inv i j ∈ C v) ∧
      (∀ c ∈ S_rep, degFull c.val = 1) ∧
      (∀ a : Subgroup.center A, degFull a.val = 1 →
        ∃ (b : Subgroup.center A) (r0 : Subgroup.center A) (k : Subgroup.center A),
          r0 ∈ S_rep ∧ rat b.val ∧ (∀ v, k.val v ∈ K v) ∧ a = b * k * r0) := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let O := fun v : P => (Valued.v (R := E v)).valuationSubring
  let incR : ∀ v : P, B →+* E v := fun v =>
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  let tw := fun (g : Γ) (x : Matrix (Fin n) (Fin n) B) =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  let : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hcharB, hcharE⟩ := center_char_aux p F V
  have : CharP B p := hcharB
  let kF := constSubfield p F
  let : Algebra (RatFunc kF) F := (constRatFuncHom p F).toAlgebra
  let hkF := isGlobalFunctionField_constSubfield p F
  let : Algebra kF L := ((algebraMap F L).comp (algebraMap kF F)).toAlgebra
  obtain ⟨kL, hF_kL, hA_kL, hAR_kL, hA_kFkL, hST_eq, hkL⟩ :=
    exists_constSubfield_ext (p := p) (F := F) (↥L)
  let : Field kL := hF_kL
  let : Algebra kL L := hA_kL
  let : Algebra (RatFunc kL) L := hAR_kL
  let : Algebra kF kL := hA_kFkL
  let dKL : ℕ := Module.finrank kF kL
  have hdKL_pos : 0 < dKL := center_dKL_pos_aux hkF.1 hkL.1
  obtain ⟨σL, hσL_def, hσL_eq⟩ := center_sigmaL_aux σ L (fun g hg => (hL_fix g hg).1)
  exact center_after_sigmaL_aux (p := p) d σ V hS hmd hσ_G hcoc hcomap j H K hj hH hK L hST_eq
    hkF hkL hcharE hL_fix hZ_loc O_orb χ γ degFull hO_inv hO_ne hO_cover hO_trans hγ_bd
    hval_F hχ_T hχ_val_zpow hdeg_eq dKL rfl hdKL_pos σL hσL_def hσL_eq

end CenterDivisors

end ICCDL
