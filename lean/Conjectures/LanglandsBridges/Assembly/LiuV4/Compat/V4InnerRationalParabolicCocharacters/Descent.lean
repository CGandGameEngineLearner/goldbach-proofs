-- Adapted from the community proof Conjectures.LanglandsBridges.V4InnerRationalParabolicCocharacters.Descent in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 898468e29dcfed66677565229e88085ecd85c2e2.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Alg
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Parabolic
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4InnerRationalParabolicCocharacters.Classify

namespace IRPC
noncomputable section
open MvPolynomial Matrix Filter IntermediateField
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
open FL PinLines RPar RPar.Roots LiuWeyl

section DescentHelpers
variable {p n r : ℕ} [Fact p.Prime] {F B : Type} [Field F] [CharP F p]
variable [Field B] [Algebra F B] [Normal F B] [IsAlgClosed B] [CharP B p]
variable {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r}
variable {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ}
variable {σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)}

/-- Find a separable element a0 ∈ G sending Q to parabSub G e and N to radSub G e,
given some g0 ∈ G doing so over B. -/
lemma find_sep_chart (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p] [Infinite F]
    {S : Set (MvPolynomial (TcV.Z n) ℤ)}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (TcV.pt g.val g.inv) q = 0)
    (hm : Shape G w D) (b0 : TcV.X r)
    {Q N : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} (hQG : Q ≤ G)
    (hsepQ : ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q, eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q, eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)})
    {g0 : (Matrix (Fin n) (Fin n) B)ˣ} (hg0 : g0 ∈ G)
    (hQ0 : ∀ x ∈ G, x ∈ Q ↔ g0⁻¹ * x * g0 ∈ parabSub G (degree w b0))
    (hN0 : ∀ x ∈ G, x ∈ N ↔ g0⁻¹ * x * g0 ∈ radSub G (degree w b0)) :
    ∃ a0 : (Matrix (Fin n) (Fin n) B)ˣ, a0 ∈ G ∧ RPar.sep F a0.val ∧
      (∀ x ∈ G, x ∈ Q ↔ a0⁻¹ * x * a0 ∈ parabSub G (degree w b0)) ∧
      (∀ x ∈ G, x ∈ N ↔ a0⁻¹ * x * a0 ∈ radSub G (degree w b0)) := by
  classical
  have ev_bind₁ {σ τ R : Type} [CommSemiring R] (a : τ → R)
      (f : σ → MvPolynomial τ R) (q : MvPolynomial σ R) :
      eval a (bind₁ f q) = eval (fun i => eval a (f i)) q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add u v hu hv => simp [map_add, hu, hv]
    | mul_X u i hu => simp [map_mul, hu]
  let e := degree w b0
  -- Build polynomial f(x) = minor e (g0.inv * x) on Z n
  let leftMul : TcV.Z n → MvPolynomial (TcV.Z n) B := fun z =>
    match z with
    | (true, i, j) => ∑ k : Fin n, C (g0.inv i k) * X (true, k, j)
    | (false, i, j) => X (false, i, j)
  let f : MvPolynomial (TcV.Z n) B := bind₁ leftMul (TcV.up (WN.cellPoly e (1 : Matrix (Fin n) (Fin n) B)))
  have hfev (x : (Matrix (Fin n) (Fin n) B)ˣ) :
      eval (TcV.pt x.val x.inv) f = WN.minor e (g0.inv * x.val) := by
    rw [ev_bind₁]
    have hcomp : eval (fun z => eval (TcV.pt x.val x.inv) (leftMul z))
        (TcV.up (WN.cellPoly e 1)) =
        eval (WG.coords (g0.inv * x.val)) (WN.cellPoly e 1) := by
      have : ∀ q : WG.P B n,
          eval (fun z => eval (TcV.pt x.val x.inv) (leftMul z)) (TcV.up q) =
          eval (WG.coords (g0.inv * x.val)) q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [TcV.up]
        | add u v hu hv => simp only [map_add, hu, hv]
        | mul_X u ij hu =>
          rcases ij with ⟨i, j⟩
          rw [map_mul, map_mul, map_mul, hu, show TcV.up (X (i, j)) = X (true, i, j) by simp [TcV.up],
            eval_X, eval_X]
          simp [leftMul, TcV.pt, WG.coords, Matrix.mul_apply]
      exact this _
    rw [hcomp, WN.cellPoly_eval, one_mul]; rfl
  have hne : ∃ x ∈ G, eval (TcV.pt x.val x.inv) f ≠ 0 := by
    refine ⟨g0, hg0, ?_⟩
    rw [hfev, g0.inv_val, WN.minor_one]
    exact one_ne_zero
  obtain ⟨wc, hwcG, hwcSep, hwcNe⟩ := e0_dense (F := F) (B := B) p hS f hne
  rw [hfev] at hwcNe
  have hopen : WN.OpenCell e (g0.inv * wc.val) := WN.minor_ne.mp hwcNe
  have hgwG : g0.inv * wc.val ∈ TcV.pts G :=
    ⟨g0⁻¹ * wc, G.mul_mem (G.inv_mem hg0) hwcG, rfl⟩
  have hgwU : IsUnit (g0.inv * wc.val) := (g0⁻¹ * wc).isUnit
  obtain ⟨q, u, hqH, huL, hqu, hquU, huU, hqP, huP⟩ :=
    WN.big_cell (TcV.gd G) (hm.co b0) (g0.inv * wc.val)
      (WG.rational_point hgwG) hgwU hopen
  obtain ⟨gq, hgq, hgqv⟩ := hm.closed q hquU hqP
  obtain ⟨gu, hgu, hguv⟩ := hm.closed u huU huP
  -- g0⁻¹ * wc = gq⁻¹ * gu, so wc⁻¹ * g0 = gu⁻¹ * gq
  let uM : (Matrix (Fin n) (Fin n) B)ˣ := gu⁻¹
  have huMG : uM ∈ G := G.inv_mem hgu
  have huML : WN.Lower e uM.val := by
    rw [show uM.val = gu.val⁻¹ from (TcV.un_inv gu).symm]
    exact (hguv ▸ huL).inv
  have hqMG : gq ∈ parabSub G e := ⟨hgq, (high_iff e _).mp (hgqv ▸ hqH)⟩
  have hrel : wc⁻¹ * g0 = uM * gq := Units.ext (by
    change wc.inv * g0.val = gu.inv * gq.val
    rw [show wc.inv = wc.val⁻¹ from (TcV.un_inv wc).symm,
        show gu.inv = gu.val⁻¹ from (TcV.un_inv gu).symm]
    have heq : gq.val * (g0.inv * wc.val) = gu.val := by rwa [hgqv, hguv]
    have heq2 : (g0.inv * wc.val) * (wc.val⁻¹ * g0.val) = 1 := by
      rw [Matrix.mul_assoc,
        show wc.val * (wc.val⁻¹ * g0.val) = (wc.val * wc.val⁻¹) * g0.val by rw [Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp wc.isUnit),
        Matrix.one_mul,
        show g0.inv = g0.val⁻¹ from (TcV.un_inv g0).symm,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp g0.isUnit)]
    have hmul := congrArg (gu.val⁻¹ * ·) (show gq.val = gu.val * (wc.val⁻¹ * g0.val) by
      rw [← heq, Matrix.mul_assoc, heq2, Matrix.mul_one])
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp gu.isUnit), Matrix.one_mul] at hmul
    exact hmul.symm)
  -- Q' := wc⁻¹ * Q * wc = uM * parabSub G e * uM⁻¹
  let Q' := Q.map (MulAut.conj wc⁻¹).toMonoidHom
  have hQ'_eq : ∀ x ∈ G, x ∈ Q' ↔ uM⁻¹ * x * uM ∈ parabSub G e := by
    intro x hxG
    constructor
    · rintro ⟨y, hyQ, rfl⟩
      have hyG : y ∈ G := by
        have : y = wc * (wc⁻¹ * y * wc) * wc⁻¹ := by group
        rw [this]; exact G.mul_mem (G.mul_mem hwcG hxG) (G.inv_mem hwcG)
      have := (hQ0 y hyG).mp hyQ
      have hconj : uM⁻¹ * (wc⁻¹ * y * wc) * uM = gq * (g0⁻¹ * y * g0) * gq⁻¹ := by
        have h1 : wc * uM = g0 * gq⁻¹ := by
          have := congrArg (wc * ·) hrel
          rw [mul_inv_cancel_left] at this
          have := congrArg (· * gq⁻¹) this
          simpa [mul_assoc] using this.symm
        have h2 : uM⁻¹ * wc⁻¹ = gq * g0⁻¹ := by
          simpa [show (wc * uM)⁻¹ = uM⁻¹ * wc⁻¹ by group, show (g0 * gq⁻¹)⁻¹ = gq * g0⁻¹ by group] using congrArg Inv.inv h1
        calc uM⁻¹ * (wc⁻¹ * y * wc) * uM
          = (uM⁻¹ * wc⁻¹) * y * (wc * uM) := by group
          _ = (gq * g0⁻¹) * y * (g0 * gq⁻¹) := by rw [h2, h1]
          _ = gq * (g0⁻¹ * y * g0) * gq⁻¹ := by group
      change uM⁻¹ * (wc⁻¹ * y * wc) * uM ∈ parabSub G e
      rw [hconj]
      exact (parabSub G e).mul_mem ((parabSub G e).mul_mem hqMG this)
        ((parabSub G e).inv_mem hqMG)
    · intro hxP
      have h1 : wc * uM = g0 * gq⁻¹ := by
        have := congrArg (wc * ·) hrel
        rw [mul_inv_cancel_left] at this
        have := congrArg (· * gq⁻¹) this
        simpa [mul_assoc] using this.symm
      have h2 : uM⁻¹ * wc⁻¹ = gq * g0⁻¹ := by
        simpa [show (wc * uM)⁻¹ = uM⁻¹ * wc⁻¹ by group, show (g0 * gq⁻¹)⁻¹ = gq * g0⁻¹ by group] using congrArg Inv.inv h1
      refine ⟨wc * x * wc⁻¹, ?_, by change wc⁻¹ * (wc * x * wc⁻¹) * (wc⁻¹)⁻¹ = x; group⟩
      apply (hQ0 _ (G.mul_mem (G.mul_mem hwcG hxG) (G.inv_mem hwcG))).mpr
      have heq : g0⁻¹ * (wc * x * wc⁻¹) * g0 = gq⁻¹ * (uM⁻¹ * x * uM) * gq := by
        calc g0⁻¹ * (wc * x * wc⁻¹) * g0
          = gq⁻¹ * (gq * g0⁻¹) * (wc * x * wc⁻¹) * (g0 * gq⁻¹) * gq := by group
          _ = gq⁻¹ * (uM⁻¹ * wc⁻¹) * (wc * x * wc⁻¹) * (wc * uM) * gq := by rw [← h2, ← h1]
          _ = gq⁻¹ * (uM⁻¹ * x * uM) * gq := by group
      rw [heq]
      exact (parabSub G e).mul_mem ((parabSub G e).mul_mem ((parabSub G e).inv_mem hqMG) hxP) hqMG
  have hwcS : RPar.sep F wc.val := fun i j => mem_separableClosure_iff.mpr (hwcSep i j)
  have hsepQ' : ∀ f : MvPolynomial (TcV.Z n) B,
      (∀ g ∈ Q', eval (TcV.pt g.val g.inv) f = 0) →
      f ∈ Ideal.span {q : MvPolynomial (TcV.Z n) B |
        (∀ g ∈ Q', eval (TcV.pt g.val g.inv) q = 0) ∧
        ∀ s, IsSeparable F (q.coeff s)} :=
    sep_ideal_conj (by change RPar.sep F wc.inv; rw [← TcV.un_inv wc]; exact hwcS.inv wc.isUnit) hsepQ
  -- Prove uM is separable via Fs-derivation!
  have huMSep : RPar.sep F uM.val := by
    by_contra hns
    have hns' : ∃ x ∈ Finset.univ.image (fun ij : Fin n × Fin n => uM.val ij.1 ij.2),
        ¬ IsSeparable F x := by
      unfold RPar.sep at hns
      push Not at hns
      obtain ⟨i, j, hij⟩ := hns
      exact ⟨uM.val i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩,
        fun hs => hij (mem_separableClosure_iff.mpr hs)⟩
    obtain ⟨K, D, hFsK, hmemK, hDs, hDmul, x0, hx0s, hx0K, hDx0⟩ :=
      exists_nonzero_sep_deriv (p := p) _ hns'
    have hD1 : D 1 = 0 := hDs 1 (mem_separableClosure_iff.mp (one_mem _))
    have huMK_mem : ∀ i j, uM.val i j ∈ K := fun i j =>
      hmemK _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    obtain ⟨uK, huK_eq⟩ := mat_unit_lift huMK_mem
    let Du : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D (uK.val i j)
    let Xmat : Matrix (Fin n) (Fin n) K := uK.inv * Du
    have hXlo : ∀ i j, e j ≤ e i → Xmat i j = 0 := by
      have hDu_lo : ∀ i j, e j ≤ e i → Du i j = 0 := by
        intro i j hle
        have hval : (uK.val i j).val = (1 : Matrix (Fin n) (Fin n) B) i j := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j)
            (congrArg Units.val huK_eq)
          simpa [huML i j hle] using this
        apply hDs
        rw [hval, Matrix.one_apply]
        split_ifs
        · exact mem_separableClosure_iff.mp (one_mem _)
        · exact mem_separableClosure_iff.mp (zero_mem _)
      intro i j hle
      change ∑ k : Fin n, uK.inv i k * Du k j = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : e j ≤ e k
      · rw [hDu_lo k j h1, mul_zero]
      · have hki : e k ≤ e i := by omega
        have huk : uK.inv i k = (1 : Matrix (Fin n) (Fin n) K) i k := by
          apply K.val.injective
          have := huML.inv
          have hinv_eq : uM.inv = uM.val⁻¹ := (TcV.un_inv uM).symm
          have hval : (uK.inv i k).val = uM.inv i k := by
            have := congrArg Units.inv huK_eq
            exact congrArg (fun M : Matrix (Fin n) (Fin n) B => M i k) this
          exact hval.trans (by rw [hinv_eq, this i k hki]; simp [Matrix.one_apply])
        rw [huk, Matrix.one_apply]
        split_ifs with hik
        · subst hik; exact absurd hki (by omega)
        · exact zero_mul _
    have hX0 : Xmat = 0 := by
      ext i j
      by_cases hle : e j ≤ e i
      · exact congrArg Subtype.val (hXlo i j hle)
      · have hlt : e i < e j := by omega
        have hpow_ne : ∃ t : Fˣ, (algebraMap F B t.val) ^ (e j - e i).toNat ≠ 1 := by
          let P : Polynomial F := Polynomial.X ^ (e j - e i).toNat - 1
          have hP0 : P ≠ 0 := by
            intro h
            have hdeg := congrArg Polynomial.natDegree h
            simp only [P, Polynomial.natDegree_zero] at hdeg
            have hd := Polynomial.natDegree_X_pow_sub_C (n := (e j - e i).toNat) (1 : F)
            have : (e j - e i).toNat = 0 := by
              rw [show (1 : Polynomial F) = Polynomial.C 1 by simp] at hdeg
              omega
            omega
          have hinf : (Set.univ \ ({0} : Set F)).Infinite :=
            Set.infinite_univ.sdiff (Set.finite_singleton 0)
          obtain ⟨u, hu0, huP⟩ : ∃ u : F, u ≠ 0 ∧ P.eval u ≠ 0 := by
            by_contra! hall
            have : ∀ u ∈ Set.univ \ ({0} : Set F), P.IsRoot u := fun u hu => hall u hu.2
            exact hP0 (P.eq_zero_of_infinite_isRoot (hinf.mono this))
          refine ⟨Units.mk0 u hu0, fun he => huP ((algebraMap F B).injective (by
            have h1 : algebraMap F B (P.eval u) = 0 := by
              simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                Polynomial.eval_one, map_sub, map_pow, map_one, Units.val_mk0] at he ⊢
              rw [he, sub_self]
            rwa [map_zero]))⟩
        obtain ⟨t, htne⟩ := hpow_ne
        let tB : Bˣ := Units.map (algebraMap F B).toMonoidHom t
        have htK : tB.val ∈ K := hFsK ((separableClosure F B).algebraMap_mem t.val)
        have hdiag_mem : ∀ a b, WY.pt e tB a b ∈ K := by
          intro a b
          simp only [WY.pt, Matrix.diagonal_apply]
          split_ifs
          · rw [Units.val_zpow_eq_zpow_val]
            cases e a with
            | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem htK k
            | negSucc k => rw [zpow_negSucc]; exact inv_mem (pow_mem htK (k + 1))
          · exact zero_mem _
        obtain ⟨ptB, hptG, hptv⟩ := hm.co b0 tB
        have hptP : ptB ∈ parabSub G e := ⟨hptG, fun a b hab => by
          rw [hptv, WY.pt, Matrix.diagonal_apply_ne _ (fun eq => hab.ne (congrArg e eq))]⟩
        obtain ⟨ptK, hptK_eq⟩ := mat_unit_lift (u := ptB) (fun a b => hptv ▸ hdiag_mem a b)
        let qK : (Matrix (Fin n) (Fin n) K)ˣ := uK * ptK * uK⁻¹
        have hqQ' : Units.map K.val.mapMatrix.toMonoidHom qK ∈ Q' := by
          have hqeq : Units.map K.val.mapMatrix.toMonoidHom qK = uM * ptB * uM⁻¹ := by
            simp only [qK, map_mul, map_inv, huK_eq, hptK_eq]
          rw [hqeq]
          apply (hQ'_eq _ (G.mul_mem (G.mul_mem huMG hptG) (G.inv_mem huMG))).mpr
          simpa [mul_assoc] using hptP
        let f0 : MvPolynomial (TcV.Z n) B :=
          ∑ a : Fin n, ∑ b : Fin n, C (uM.inv i a * uM.val b j) * X (true, a, b)
        have hf0_van : ∀ y ∈ Q', eval (TcV.pt y.val y.inv) f0 = 0 := by
          intro y hy
          have hyG : y ∈ G := by
            obtain ⟨z, hz, rfl⟩ := hy
            exact G.mul_mem (G.mul_mem (G.inv_mem hwcG) (hQG hz)) hwcG
          have hyP := (hQ'_eq y hyG).mp hy
          have := hyP.2 i j hlt
          have hsum : eval (TcV.pt y.val y.inv) f0 = (uM.inv * y.val * uM.val) i j := by
            simp only [f0, map_sum, map_mul, eval_C, eval_X, TcV.pt, ↓reduceIte,
              Matrix.mul_apply]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
          rw [hsum]; exact this
        have hder0 := eval_deriv_ideal_zero hFsK D hDmul hDs hsepQ' qK hqQ' f0 hf0_van
        have hDpt_zero : (Matrix.of fun a b => D (ptK.val a b)) = 0 := by
          ext a b
          have hval : (ptK.val a b).val = WY.pt e tB a b := by
            have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b)
              (congrArg Units.val hptK_eq)
            exact this.trans (congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) hptv)
          exact congrArg Subtype.val (hDs (ptK.val a b) (by
            rw [hval]
            have htB_s : tB.val ∈ separableClosure F B := (separableClosure F B).algebraMap_mem t.val
            exact mem_separableClosure_iff.mp (diag_sep htB_s e a b)))
        have hDq : (Matrix.of fun a b => D (qK.val a b)) =
            uK.val * (Xmat * ptK.val - ptK.val * Xmat) * uK.inv := by
          change (Matrix.of fun a b => D ((uK.val * ptK.val * uK.inv) a b)) = _
          rw [mat_deriv_mul D hDmul (uK.val * ptK.val) uK.inv,
              mat_deriv_mul D hDmul uK.val ptK.val,
              hDpt_zero, mat_deriv_inv D hDmul hD1 uK]
          simp only [Matrix.mul_zero, add_zero, Matrix.mul_neg, Xmat, Du]
          rw [mul_sub, sub_mul]
          simp only [Matrix.mul_assoc, sub_eq_add_neg]
          rw [← Matrix.mul_assoc uK.val uK.inv, uK.val_inv, Matrix.one_mul, add_comm]
        have hcoeff1 : (eval₂ Polynomial.C
            (fun z => Polynomial.C (TcV.pt qK.val qK.inv z).val +
              Polynomial.X * Polynomial.C (D (TcV.pt qK.val qK.inv z)).val) f0).coeff 1 =
            ((Xmat * ptK.val - ptK.val * Xmat) i j).val := by
          let dpt : TcV.Z n → Polynomial B := fun z =>
            Polynomial.C (TcV.pt qK.val qK.inv z).val +
              Polynomial.X * Polynomial.C (D (TcV.pt qK.val qK.inv z)).val
          have hcsum {ι : Type} (s : Finset ι) (g : ι → Polynomial B) :
              (∑ x ∈ s, g x).coeff 1 = ∑ x ∈ s, (g x).coeff 1 := map_sum (Polynomial.lcoeff B 1) g s
          have hlhs : (eval₂ Polynomial.C dpt f0).coeff 1 =
              ∑ a : Fin n, ∑ b : Fin n, (uM.inv i a * uM.val b j) * (D (qK.val a b)).val := by
            change (eval₂Hom Polynomial.C dpt f0).coeff 1 = _
            dsimp only [f0]
            simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', hcsum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [dpt, TcV.pt, ↓reduceIte, mul_add, Polynomial.coeff_add]
            rw [show Polynomial.C (uM.inv i a) * Polynomial.C (uM.val b j) *
                Polynomial.C (qK.val a b).val =
                Polynomial.C (uM.inv i a * uM.val b j * (qK.val a b).val) by rw [← map_mul, ← map_mul],
              Polynomial.coeff_C_succ, zero_add,
              show Polynomial.C (uM.inv i a) * Polynomial.C (uM.val b j) *
                (Polynomial.X * Polynomial.C (D (qK.val a b)).val) =
                Polynomial.X * Polynomial.C (uM.inv i a * uM.val b j * (D (qK.val a b)).val) by
                rw [map_mul, map_mul]; ring,
              Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
          rw [hlhs]
          have hval : ((uK.inv * (Matrix.of fun a b => D (qK.val a b)) * uK.val) i j).val =
              ∑ a : Fin n, ∑ b : Fin n,
                (uM.inv i a * uM.val b j) * (D (qK.val a b)).val := by
            change K.val (∑ b : Fin n, (∑ a : Fin n, uK.inv i a * D (qK.val a b)) * uK.val b j) = _
            rw [map_sum]; simp_rw [Finset.sum_mul, map_sum, map_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have ha : (uK.inv i a).val = uM.inv i a := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i a) (congrArg Units.inv huK_eq)
            have hb : (uK.val b j).val = uM.val b j := congrArg (fun M : Matrix (Fin n) (Fin n) B => M b j) (congrArg Units.val huK_eq)
            change (uK.inv i a).val * (D (qK.val a b)).val * (uK.val b j).val = _
            rw [ha, hb]; ring
          rw [← hval, hDq]
          have hcanc : uK.inv * (uK.val * (Xmat * ptK.val - ptK.val * Xmat) * uK.inv) * uK.val =
              Xmat * ptK.val - ptK.val * Xmat := by
            simp only [Matrix.mul_assoc, uK.inv_val, Matrix.mul_one, Matrix.one_mul]
            rw [← Matrix.mul_assoc uK.inv uK.val, uK.inv_val, Matrix.one_mul]
          rw [hcanc]
        change (eval₂ Polynomial.C (fun z => Polynomial.C (TcV.pt qK.val qK.inv z).val + Polynomial.X * Polynomial.C (D (TcV.pt qK.val qK.inv z)).val) f0).coeff 1 = 0 at hder0
        rw [hcoeff1] at hder0
        have hdiag_eq : ((Xmat * ptK.val - ptK.val * Xmat) i j).val =
            (Xmat i j).val * ((tB ^ e j : Bˣ).val - (tB ^ e i : Bˣ).val) := by
          have hpv (a b) : (ptK.val a b).val = WY.pt e tB a b :=
            (congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) (congrArg Units.val hptK_eq)).trans
              (congrArg (fun M : Matrix (Fin n) (Fin n) B => M a b) hptv)
          change K.val (∑ k, Xmat i k * ptK.val k j - ∑ k, ptK.val i k * Xmat k j) = _
          rw [map_sub, map_sum, map_sum]; simp_rw [map_mul]
          change ∑ k, (Xmat i k).val * (ptK.val k j).val - ∑ k, (ptK.val i k).val * (Xmat k j).val = _
          simp only [hpv, WY.pt, Matrix.diagonal_apply]
          simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          ring
        rw [hdiag_eq] at hder0
        have hdiff_ne : (tB ^ e j : Bˣ).val - (tB ^ e i : Bˣ).val ≠ 0 := by
          intro h0
          have heq := sub_eq_zero.mp h0
          apply htne
          have : (tB ^ (e j - e i) : Bˣ).val = 1 := by
            rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ (Units.ne_zero tB),
              ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, heq,
              div_self (Units.ne_zero _)]
          have hnn : 0 ≤ e j - e i := by omega
          rw [← Int.toNat_of_nonneg hnn, zpow_natCast, Units.val_pow_eq_pow_val] at this
          exact this
        exact congrArg Subtype.val (K.val.injective (by simpa using (mul_eq_zero.mp hder0).resolve_right hdiff_ne))
    have hDu0 : Du = 0 := by
      have : uK.val * Xmat = Du := by
        simp only [Xmat, ← Matrix.mul_assoc, uK.val_inv, Matrix.one_mul]
      rw [← this, hX0, Matrix.mul_zero]
    obtain ⟨ij, _, hx0_eq⟩ := Finset.mem_image.mp hx0s
    apply hDx0
    have := congrArg (fun M : Matrix (Fin n) (Fin n) K => M ij.1 ij.2) hDu0
    have hval : (uK.val ij.1 ij.2).val = uM.val ij.1 ij.2 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M ij.1 ij.2) (congrArg Units.val huK_eq)
    have heq : (⟨x0, hx0K⟩ : K) = uK.val ij.1 ij.2 := Subtype.ext (hx0_eq.symm.trans hval.symm)
    rw [heq]; exact this
  -- Set a0 := wc * uM!
  refine ⟨wc * uM, G.mul_mem hwcG huMG, hwcS.mul huMSep, ?_, ?_⟩
  · intro x hxG
    have h1 : wc * uM = g0 * gq⁻¹ := by
      have := congrArg (wc * ·) hrel
      rw [mul_inv_cancel_left] at this
      have := congrArg (· * gq⁻¹) this
      simpa [mul_assoc] using this.symm
    have h2 : (wc * uM)⁻¹ = gq * g0⁻¹ := by simpa [show (wc * uM)⁻¹ = uM⁻¹ * wc⁻¹ by group, show (g0 * gq⁻¹)⁻¹ = gq * g0⁻¹ by group] using congrArg Inv.inv h1
    rw [hQ0 x hxG]
    have hconj : (wc * uM)⁻¹ * x * (wc * uM) = gq * (g0⁻¹ * x * g0) * gq⁻¹ := by
      calc (wc * uM)⁻¹ * x * (wc * uM)
        = (gq * g0⁻¹) * x * (g0 * gq⁻¹) := by rw [h2, h1]
        _ = gq * (g0⁻¹ * x * g0) * gq⁻¹ := by group
    rw [hconj]
    constructor
    · intro hxP
      exact (parabSub G e).mul_mem ((parabSub G e).mul_mem hqMG hxP) ((parabSub G e).inv_mem hqMG)
    · intro hxP
      have := (parabSub G e).mul_mem ((parabSub G e).mul_mem ((parabSub G e).inv_mem hqMG) hxP) hqMG
      simpa [mul_assoc] using this
  · intro x hxG
    have h1 : wc * uM = g0 * gq⁻¹ := by
      have := congrArg (wc * ·) hrel
      rw [mul_inv_cancel_left] at this
      have := congrArg (· * gq⁻¹) this
      simpa [mul_assoc] using this.symm
    have h2 : (wc * uM)⁻¹ = gq * g0⁻¹ := by simpa [show (wc * uM)⁻¹ = uM⁻¹ * wc⁻¹ by group, show (g0 * gq⁻¹)⁻¹ = gq * g0⁻¹ by group] using congrArg Inv.inv h1
    rw [hN0 x hxG]
    have hconj : (wc * uM)⁻¹ * x * (wc * uM) = gq * (g0⁻¹ * x * g0) * gq⁻¹ := by
      calc (wc * uM)⁻¹ * x * (wc * uM)
        = (gq * g0⁻¹) * x * (g0 * gq⁻¹) := by rw [h2, h1]
        _ = gq * (g0⁻¹ * x * g0) * gq⁻¹ := by group
    rw [hconj]
    constructor
    · intro hxN
      exact (radSub_normal_parabSub e).2 gq hqMG _ hxN
    · intro hxN
      have := (radSub_normal_parabSub e).2 gq⁻¹ ((parabSub G e).inv_mem hqMG) _ hxN
      simpa [mul_assoc] using this

lemma lift_sum_rad {ι : Type} {e : Fin n → ℤ} {m : ℤ} (hm : 0 < m)
    (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) B)
    (h : ∀ i ∈ s, ∃ y ∈ radSub G e, RPar.sep F y.val ∧ RPar.deep e m y.val ∧
      RPar.layer e m y.val = f i) :
    ∃ y ∈ radSub G e, RPar.sep F y.val ∧ RPar.deep e m y.val ∧
      RPar.layer e m y.val = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, (radSub G e).one_mem, RPar.sep.one F, RPar.deep_one, by simpa using RPar.layer_one hm⟩
  | @insert a s ha ih =>
    obtain ⟨y1, hy1N, hy1s, hy1d, hy1e⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨y2, hy2N, hy2s, hy2d, hy2e⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hd, hl⟩ := hy1d.prod hy2d hm
    exact ⟨y1 * y2, (radSub G e).mul_mem hy1N hy2N, hy1s.mul hy2s, hd, by
      rw [Finset.sum_insert ha, ← hy1e, ← hy2e]; exact hl⟩

private lemma ga_mul_eq (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)) (g : B ≃ₐ[F] B)
    (x y : Matrix (Fin n) (Fin n) B) :
    RPar.ga σ g (x * y) = RPar.ga σ g x * RPar.ga σ g y := by
  ext i j
  simp only [RPar.ga_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Fintype.sum_equiv (σ g⁻¹).symm _ _ fun k => by simp

private lemma ga_one_eq (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n)) (g : B ≃ₐ[F] B) :
    RPar.ga σ g (1 : Matrix (Fin n) (Fin n) B) = 1 := by
  ext i j; simp only [RPar.ga_apply, Matrix.one_apply, (σ g⁻¹).injective.eq_iff]
  split_ifs <;> simp

private lemma inv_zpow_u {A : Type} [CommGroup A] (a : A) (k : ℤ) : a⁻¹ ^ k = (a ^ k)⁻¹ := by
  cases k with
  | ofNat m => simp
  | negSucc m => simp

private lemma refines_of_sameP (hm : Shape G w D) (hr : Refl D) (h2 : Two D)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {b1 b2 : TcV.X r} (hs : ∀ x ∈ TcV.pts G, WN.High (degree w b1) 0 x ↔ WN.High (degree w b2) 0 x) :
    Refines D b1 b2 := by
  intro d hd hlt
  have hnd : (-d.1, -d.2) ∈ D := negative hr h2 hd
  obtain ⟨⟨hne, A, hpin⟩, _⟩ := (hm.2.2.2.2.2.2 (-d.1) (-d.2)).mp hnd
  have hpos1 : 0 < TcV.pair (-d.1) b1 := by rw [pneg]; omega
  obtain ⟨hAne, hAG, hAw⟩ := (PinLines.pin_iff ht).mp hpin
  have hGst : FL.stable T G := fun t x hx =>
    G.mul_mem (G.mul_mem (T.inside ⟨t, rfl⟩) hx) (G.inv_mem (T.inside ⟨t, rfl⟩))
  have hAps : A ∈ FL.tangent (posStream T G (-d.1)) :=
    FL.tangent_posStream (ZIrred_of_irred_WG G hm.irr) (ZClosed_of_WG G hm.closed)
      hGst hne hAG hAw
  have hle : posStream T G (-d.1) ≤ parabSub G (degree w b2) := fun x hx => by
    have h1 := posStream_le_parab ht le_rfl hpos1.le hx
    exact ⟨h1.1, (high_iff _ _).mp ((hs x.val ⟨x, h1.1, rfl⟩).mp ((high_iff _ _).mpr h1.2))⟩
  have hAP2 : A ∈ FL.tangent (parabSub G (degree w b2)) :=
    (PinLines.tangent_bridge _ A).mp fun f hf =>
      (PinLines.tangent_bridge _ A).mpr hAps f fun x hx => hf x (hle hx)
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, A i j ≠ 0 := by
    by_contra! hall; exact hAne (Matrix.ext hall)
  have hge : degree w b2 j ≤ degree w b2 i := by
    by_contra! hlt2
    have h0 := (PinLines.tangent_bridge _ A).mpr hAP2 (X (true, i, j)) fun x hx => by
      simpa [Orbit4.point] using hx.2 i j hlt2
    exact hij (by simpa [Orbit4.jet, Orbit4.dir, Orbit4.base] using h0)
  have hle0 : TcV.pair d.1 b2 ≤ 0 := by
    have heq := hpin.2.1 i j hij
    have : 0 ≤ TcV.pair (w i - w j) b2 := by rw [pair_sub_l]; change 0 ≤ degree w b2 i - degree w b2 j; omega
    rw [heq, pneg] at this; omega
  rcases eq_or_lt_of_le hle0 with h0 | hlt'
  · have := RPar.Roots.rootBound hm (fun x hx => (hs x hx).symm) hd h0
    omega
  · exact hlt'

lemma parabSub_eq_of_refines (hm : Shape G w D) (hr : Refl D) (h2 : Two D)
    {b1 b2 : TcV.X r} (h12 : Refines D b1 b2) (h21 : Refines D b2 b1) :
    parabSub G (degree w b1) = parabSub G (degree w b2) := by
  ext x; constructor <;> intro hx
  · exact ⟨hx.1, (high_iff _ _).mp (RPar.transferHigh (TcV.gd G) hm.irr hm.closed
      (hm.co b1) (hm.co b2) (RPar.Roots.negIncl hm h21) ⟨x, hx.1, rfl⟩ ((high_iff _ _).mpr hx.2))⟩
  · exact ⟨hx.1, (high_iff _ _).mp (RPar.transferHigh (TcV.gd G) hm.irr hm.closed
      (hm.co b2) (hm.co b1) (RPar.Roots.negIncl hm h12) ⟨x, hx.1, rfl⟩ ((high_iff _ _).mpr hx.2))⟩

lemma radSub_eq_of_parab_eq (hm : Shape G w D) (hreg : Reg D h) (hr : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {b1 b2 : TcV.X r} (hpeq : parabSub G (degree w b1) = parabSub G (degree w b2)) :
    radSub G (degree w b1) = radSub G (degree w b2) := by
  obtain ⟨u1, hm1⟩ := radical_spec hm hreg hr h2 huniq hno2 ht b1
  obtain ⟨u2, hm2⟩ := radical_spec hm hreg hr h2 huniq hno2 ht b2
  exact le_antisymm (hm2 _ (hpeq ▸ u1)) (hm1 _ (hpeq.symm ▸ u2))

private lemma comm_diag_levi (hm : Shape G w D) (hr : Refl D) (h2 : Two D)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {b1 b2 : TcV.X r} (h12 : Refines D b1 b2) (h21 : Refines D b2 b1)
    (c : Bˣ) {l : (Matrix (Fin n) (Fin n) B)ˣ} (hl : l ∈ leviSub G (degree w b1)) :
    Commute l.val (WY.pt (degree w b2) c) := by
  let L1 := leviSub G (degree w b1)
  let M := WY.pt (degree w b2) c
  let CM : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
    { carrier := {x | x ∈ L1 ∧ Commute x.val M}
      one_mem' := ⟨L1.one_mem, Commute.one_left M⟩
      mul_mem' := fun hx hy => ⟨L1.mul_mem hx.1 hy.1, hx.2.mul_left hy.2⟩
      inv_mem' := fun {x} hx => ⟨L1.inv_mem hx.1, by
        change x.inv * M = M * x.inv
        have hc : x.val * M = M * x.val := hx.2
        calc x.inv * M
          = x.inv * (M * x.val) * x.inv := by simp only [Matrix.mul_assoc, x.val_inv, Matrix.mul_one]
          _ = x.inv * (x.val * M) * x.inv := by rw [← hc]
          _ = M * x.inv := by rw [← Matrix.mul_assoc, x.inv_val, Matrix.one_mul]⟩ }
  have hL1_cl : ZClosed L1 := leviSub_closed (ZClosed_of_WG G hm.closed) _
  have hCM_cl : ZClosed CM := fun x hx => by
    refine ⟨hL1_cl x fun f hf => hx f fun y hy => hf y hy.1, ?_⟩
    change x.val * M = M * x.val
    ext i j
    let f : MvPolynomial (TcV.Z n) B :=
      (∑ k : Fin n, X (true, i, k) * C (M k j)) - (∑ k : Fin n, C (M i k) * X (true, k, j))
    have hf0 : eval (TcV.pt x.val x.inv) f = 0 := hx f fun y hy => by
      have hc := congrArg (fun N : Matrix (Fin n) (Fin n) B => N i j) hy.2
      simp only [f, map_sub, map_sum, map_mul, eval_X, eval_C, Matrix.mul_apply] at hc ⊢
      exact sub_eq_zero.mpr hc
    simp only [f, map_sub, map_sum, map_mul, eval_X, eval_C, Matrix.mul_apply] at hf0
    exact sub_eq_zero.mp hf0
  let part := PI.SS.partGroup CM
  have hpart_cl : ZClosed part := PI.SS.part_closed CM hCM_cl
  have hpart_irred : ZIrreducible part := InnerForms.irr_part CM
  have hTL1 : T.t.range ≤ L1 := by
    rintro _ ⟨t, rfl⟩
    exact ⟨T.inside ⟨t, rfl⟩, fun i j hij => by
      rw [ht t, TcV.T, Matrix.diagonal_apply_ne _ fun eq => hij (congrArg _ eq)]⟩
  have hT_part : T.t.range ≤ part := fun x hx =>
    ⟨T.t.range, torus_irred T, fun y hy => by
      obtain ⟨t, rfl⟩ := hy
      refine ⟨hTL1 ⟨t, rfl⟩, ?_⟩
      change (T.t t).val * M = M * (T.t t).val
      rw [ht t, TcV.T]
      change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> ring,
     T.t.range.one_mem, hx⟩
  have hL1_st : FL.stable T L1 := fun t x hx => by
    refine ⟨G.mul_mem (G.mul_mem (T.inside ⟨t, rfl⟩) hx.1) (G.inv_mem (T.inside ⟨t, rfl⟩)), fun i j hij => ?_⟩
    change ((T.t t).val * x.val * (T.t t).inv) i j = 0
    rw [show (T.t t).inv = (T.t t).val⁻¹ from (TcV.un_inv (T.t t)).symm, ht t]
    have hinv : (TcV.T w t)⁻¹ = TcV.T w (fun m => (t m)⁻¹) := by
      rw [Matrix.inv_eq_right_inv]; ext a b'; simp only [TcV.T, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · rw [← Units.val_mul]; have : TcV.ev t (w a) * TcV.ev (fun m => (t m)⁻¹) (w a) = 1 := by
          unfold TcV.ev; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun m _ => by rw [inv_zpow_u, mul_inv_cancel]
        rw [this, Units.val_one]
      · rfl
    rw [hinv, TcV.T, TcV.T, Matrix.mul_diagonal, Matrix.diagonal_mul, hx.2 i j hij]; simp
  let TL1 : TorusChart r L1 :=
    { t := T.t, inside := hTL1, injective := T.injective, regular := T.regular,
      inverse := T.inverse, maximal := fun g hg hc => T.maximal g hg.1 hc }
  have hle : L1 ≤ part := by
    apply FL.group_of_posStreams TL1 (leviSub_irred hm b1) hL1_cl
      (fun x (hx : x ∈ part) => (PI.SS.part_subset CM hx).1)
      hpart_irred hpart_cl hT_part
    intro a ha ho
    obtain ⟨Y, hYL, hYn, hYw⟩ := ho
    have hYG : Y ∈ FL.tangent G := (PinLines.tangent_bridge G Y).mp fun f hf =>
      (PinLines.tangent_bridge L1 Y).mpr hYL f fun x hx => hf x hx.1
    have hYwt : ∀ i j, Y i j ≠ 0 → w i - w j = a := (PinMatrix.weight_iff TL1.t ht a Y).mpr hYw
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, Y i j ≠ 0 := by
      by_contra! hall; exact hYn (Matrix.ext hall)
    have hne : i ≠ j := fun he => by subst he; exact ha (by rw [← hYwt i i hij, sub_self])
    have hlie : WG.lie (TcV.pts G) Y := RPar.Roots.pinLie ((PinLines.pin_iff ht).mpr ⟨hYn, hYG, hYw⟩)
    obtain ⟨c', hc'⟩ := RPar.Roots.witness hm hlie hne hij
    rw [hYwt i j hij] at hc'
    have hab1 : TcV.pair a b1 = 0 := by
      have hbd : degree w b1 i = degree w b1 j := by
        by_contra hne_d
        have h0 := (PinLines.tangent_bridge L1 Y).mpr hYL (X (true, i, j)) fun x hx => by
          simpa [Orbit4.point] using hx.2 i j hne_d
        exact hij (by simpa [Orbit4.jet, Orbit4.dir, Orbit4.base] using h0)
      rw [← hYwt i j hij, pair_sub_l]; exact sub_eq_zero.mpr hbd
    have hab2 : TcV.pair a b2 = 0 := by
      have hle2 : TcV.pair a b2 ≤ 0 := by
        by_contra! hgt
        have hneg_lt : TcV.pair (-a) b2 < 0 := by rw [pneg]; omega
        have := h21 (-a, -c') (negative hr h2 hc') hneg_lt
        change TcV.pair (-a) b1 < 0 at this; rw [pneg] at this; omega
      have hge2 : 0 ≤ TcV.pair a b2 := by
        by_contra! hlt
        have := h21 (a, c') hc' hlt
        change TcV.pair a b1 < 0 at this; omega
      omega
    have hps_le : posStream TL1 L1 a ≤ CM := fun x hx =>
      ⟨hx.1, posStream_comm_diag ht hab2 hx c⟩
    exact fun x hx => ⟨posStream TL1 L1 a, FL.posStream_irred (fun t x hx => hL1_st t x hx) ha,
      hps_le, (posStream TL1 L1 a).one_mem, hx⟩
  exact (PI.SS.part_subset CM (hle hl)).2

private lemma blockMat_conj_diag (e : Fin n → ℤ) {x : (Matrix (Fin n) (Fin n) B)ˣ}
    (hx : ∀ i j, e i < e j → x.val i j = 0) (hxinv : ∀ i j, e i < e j → x.inv i j = 0)
    (v : Fin n → ℤ) (c : Bˣ) :
    blockMat e (x.val * WY.pt v c * x.inv) =
      blockMat e x.val * WY.pt v c * blockMat e x.inv := by
  have hdiag : ∀ i j, e i < e j → WY.pt v c i j = 0 := fun i j hij =>
    Matrix.diagonal_apply_ne _ fun eq => hij.ne (congrArg e eq)
  have hmul : ∀ i j, e i < e j → (x.val * WY.pt v c) i j = 0 := fun i j hij => by
    simp only [WY.pt, Matrix.mul_diagonal]; rw [hx i j hij, zero_mul]
  rw [blockMat_mul e hmul hxinv, blockMat_mul e hx hdiag]
  congr 2; ext i j; simp only [blockMat, WY.pt, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma tw0_preserves_radSub (hm : Shape G w D) (hreg : Reg D h) (hr : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    (hact_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, y.val = RPar.ga σ g x.val)
    {b : TcV.X r}
    (d0 : (B ≃ₐ[F] B) → (Matrix (Fin n) (Fin n) B)ˣ) (hd0_G : ∀ g, d0 g ∈ G)
    (hP0_iff : ∀ g, ∀ x ∈ G, x ∈ parabSub G (degree w b) ↔
      ∃ y ∈ parabSub G (degree w b), y.val = (d0 g).val * RPar.ga σ g x.val * (d0 g).inv)
    (g : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ radSub G (degree w b)) :
    ∃ y ∈ radSub G (degree w b), y.val = (d0 g).val * RPar.ga σ g x.val * (d0 g).inv := by
  let e := degree w b
  let P0 := parabSub G e
  let N0 := radSub G e
  let tw0 := fun (g' : B ≃ₐ[F] B) (M : Matrix (Fin n) (Fin n) B) =>
    (d0 g').val * RPar.ga σ g' M * (d0 g').inv
  let invTw (M : Matrix (Fin n) (Fin n) B) : Matrix (Fin n) (Fin n) B :=
    RPar.ga σ g⁻¹ ((d0 g).inv * M * (d0 g).val)
  have htw_invTw (M : Matrix (Fin n) (Fin n) B) : tw0 g (invTw M) = M := by
    simp only [tw0, invTw, ← RPar.ga_mul, mul_inv_cancel, RPar.ga_one]
    rw [show (d0 g).val * ((d0 g).inv * M * (d0 g).val) * (d0 g).inv =
        ((d0 g).val * (d0 g).inv) * M * ((d0 g).val * (d0 g).inv) by simp only [Matrix.mul_assoc],
      (d0 g).val_inv, Matrix.one_mul, Matrix.mul_one]
  have hinvTw_tw (M : Matrix (Fin n) (Fin n) B) : invTw (tw0 g M) = M := by
    simp only [tw0, invTw]
    rw [show (d0 g).inv * ((d0 g).val * RPar.ga σ g M * (d0 g).inv) * (d0 g).val =
        ((d0 g).inv * (d0 g).val) * RPar.ga σ g M * ((d0 g).inv * (d0 g).val) by simp only [Matrix.mul_assoc],
      (d0 g).inv_val, Matrix.one_mul, Matrix.mul_one, ← RPar.ga_mul, inv_mul_cancel, RPar.ga_one]
  have htw_mul (M1 M2 : Matrix (Fin n) (Fin n) B) : tw0 g (M1 * M2) = tw0 g M1 * tw0 g M2 := by
    simp only [tw0, ga_mul_eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (d0 g).inv (d0 g).val, (d0 g).inv_val, Matrix.one_mul]
  have htw_one : tw0 g 1 = 1 := by simp only [tw0, ga_one_eq, Matrix.mul_one, (d0 g).val_inv]
  have hinvTw_mul (M1 M2 : Matrix (Fin n) (Fin n) B) : invTw (M1 * M2) = invTw M1 * invTw M2 := by
    simp only [invTw]
    have : (d0 g).inv * (M1 * M2) * (d0 g).val =
        ((d0 g).inv * M1 * (d0 g).val) * ((d0 g).inv * M2 * (d0 g).val) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (d0 g).val (d0 g).inv, (d0 g).val_inv, Matrix.one_mul]
    rw [this, ga_mul_eq]
  have hinvTw_one : invTw 1 = 1 := by simp only [invTw, Matrix.mul_one, (d0 g).inv_val, ga_one_eq]
  let N1 : Subgroup (Matrix (Fin n) (Fin n) B)ˣ :=
    { carrier := {y | ∃ z ∈ N0, y.val = tw0 g z.val}
      one_mem' := ⟨1, N0.one_mem, htw_one.symm⟩
      mul_mem' := fun {y1 y2} ⟨z1, hz1, he1⟩ ⟨z2, hz2, he2⟩ =>
        ⟨z1 * z2, N0.mul_mem hz1 hz2, by change y1.val * y2.val = tw0 g (z1.val * z2.val); rw [he1, he2, htw_mul]⟩
      inv_mem' := fun {y} ⟨z, hz, he⟩ =>
        ⟨z⁻¹, N0.inv_mem hz, by
          have hm1 : y.val * tw0 g z.inv = 1 := by rw [he, ← htw_mul, z.val_inv, htw_one]
          calc y.inv = y.inv * (y.val * tw0 g z.inv) := by rw [hm1, Matrix.mul_one]
            _ = tw0 g z.inv := by rw [← Matrix.mul_assoc, y.inv_val, Matrix.one_mul]⟩ }
  have hN1_le_P0 : N1 ≤ P0 := by
    rintro y ⟨z, hz, hy⟩
    obtain ⟨y', hy'P0, hy'v⟩ := (hP0_iff g z (radSub_le_parabSub e hz).1).mp (radSub_le_parabSub e hz)
    have heq : y = y' := Units.ext (hy.trans hy'v.symm)
    rwa [heq]
  have hN1_norm : NormalIn N1 P0 := by
    refine ⟨hN1_le_P0, fun y hyP0 z hzN1 => ?_⟩
    obtain ⟨z0, hz0, hz⟩ := hzN1
    have hinv_u : ∃ y0 ∈ G, y0.val = invTw y.val := by
      let u := (d0 g)⁻¹ * y * d0 g
      obtain ⟨y0, hy0G, hy0v⟩ := hact_G g⁻¹ u (G.mul_mem (G.mul_mem (G.inv_mem (hd0_G g)) hyP0.1) (hd0_G g))
      exact ⟨y0, hy0G, hy0v⟩
    obtain ⟨y0, hy0G, hy0v⟩ := hinv_u
    have hy0_P0 : y0 ∈ P0 := (hP0_iff g y0 hy0G).mpr ⟨y, hyP0, by rw [hy0v]; exact (htw_invTw y.val).symm⟩
    refine ⟨y0 * z0 * y0⁻¹, (radSub_normal_parabSub e).2 y0 hy0_P0 z0 hz0, ?_⟩
    have hy0i : y0.inv = invTw y.inv := by
      have hm1 : y0.val * invTw y.inv = 1 := by rw [hy0v, ← hinvTw_mul, y.val_inv, hinvTw_one]
      calc y0.inv = y0.inv * (y0.val * invTw y.inv) := by rw [hm1, Matrix.mul_one]
        _ = invTw y.inv := by rw [← Matrix.mul_assoc, y0.inv_val, Matrix.one_mul]
    have hinv_p : (y * z * y⁻¹).val = y.val * z.val * y.inv := rfl
    rw [hinv_p, hz]
    change _ = tw0 g (y0.val * z0.val * y0.inv)
    rw [htw_mul, htw_mul, hy0v, hy0i, htw_invTw, htw_invTw]
  have hN1_unip : ∀ y ∈ N1, (y.val - 1) ^ n = 0 := by
    rintro y ⟨z, hz, hy⟩
    rw [hy, ← htw_one, show tw0 g z.val - tw0 g 1 = tw0 g (z.val - 1) by
      simp only [tw0, mul_sub, sub_mul, map_sub]]
    have hpow : ∀ k : ℕ, (tw0 g (z.val - 1)) ^ k = tw0 g ((z.val - 1) ^ k) := fun k => by
      induction k with
      | zero => simp [htw_one]
      | succ k ih => rw [pow_succ, pow_succ, ih, ← htw_mul]
    rw [hpow, radSub_unip e hz]; simp [tw0]
  -- ZClosed N1 via pullG, ZIrreducible N1 via pushG
  let pullG (f : MvPolynomial (TcV.Z n) B) : MvPolynomial (TcV.Z n) B :=
    bind₁ (conjVars (d0 g)⁻¹) (rename (fun ⟨b', i, j⟩ => (b', σ g i, σ g j)) (map g.toRingHom f))
  have heval_pull (y : (Matrix (Fin n) (Fin n) B)ˣ) (x0 : (Matrix (Fin n) (Fin n) B)ˣ)
      (hx0 : x0.val = invTw y.val) (f : MvPolynomial (TcV.Z n) B) :
      eval (TcV.pt y.val y.inv) (pullG f) = g (eval (TcV.pt x0.val x0.inv) f) := by
    unfold pullG
    rw [eval_conjVars, eval_rename]
    have hx0i : x0.inv = invTw y.inv := by
      have hm1 : x0.val * invTw y.inv = 1 := by rw [hx0, ← hinvTw_mul, y.val_inv, hinvTw_one]
      calc x0.inv = x0.inv * (x0.val * invTw y.inv) := by rw [hm1, Matrix.mul_one]
        _ = invTw y.inv := by rw [← Matrix.mul_assoc, x0.inv_val, Matrix.one_mul]
    have hcomp : (TcV.pt ((d0 g)⁻¹ * y * d0 g).val ((d0 g)⁻¹ * y * d0 g).inv ∘
        fun ⟨b', i, j⟩ => (b', σ g i, σ g j)) = fun z => g (TcV.pt x0.val x0.inv z) := by
      funext ⟨b', i, j⟩
      cases b'
      · have hi : ((d0 g)⁻¹ * y * d0 g).inv = (d0 g).inv * y.inv * (d0 g).val :=
          congrArg Units.val (show ((d0 g)⁻¹ * y * d0 g)⁻¹ = (d0 g)⁻¹ * y⁻¹ * d0 g by group)
        simp only [Function.comp_apply, TcV.pt, Bool.false_eq_true, ↓reduceIte, hi, hx0i, invTw,
          RPar.ga_apply, inv_inv]
        exact (g.apply_symm_apply _).symm
      · simp only [Function.comp_apply, TcV.pt, ↓reduceIte, hx0, invTw, RPar.ga_apply, inv_inv]
        exact (g.apply_symm_apply _).symm
    change eval (TcV.pt ((d0 g)⁻¹ * y * d0 g).val ((d0 g)⁻¹ * y * d0 g).inv ∘
      fun ⟨b', i, j⟩ => (b', σ g i, σ g j)) (map g.toRingHom f) = _
    rw [hcomp]
    have hmap_ev : ∀ q : MvPolynomial (TcV.Z n) B,
        eval (fun z => g (TcV.pt x0.val x0.inv z)) (map g.toRingHom q) =
        g (eval (TcV.pt x0.val x0.inv) q) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | mul_X u z hu => simp only [map_mul, eval_X, map_X, hu]
    exact hmap_ev f
  have hN1_cl : ZClosed N1 := fun y hy => by
    have hyG : y ∈ G := ZClosed_of_WG G hm.closed y fun f hf =>
      hy f fun z hz => hf z (hN1_le_P0 hz).1
    obtain ⟨x0, hx0G, hx0v⟩ := hact_G g⁻¹ ((d0 g)⁻¹ * y * d0 g)
      (G.mul_mem (G.mul_mem (G.inv_mem (hd0_G g)) hyG) (hd0_G g))
    have hx0N : x0 ∈ N0 := radSub_closed (ZClosed_of_WG G hm.closed) e x0 fun f hf => by
      have h0 : eval (TcV.pt y.val y.inv) (pullG f) = 0 := by
        rw [← entriesInv_eq_pt y]; apply hy (pullG f); intro z ⟨z0, hz0, hz⟩
        rw [entriesInv_eq_pt z, heval_pull z z0 (by rw [hz, hinvTw_tw]), ← entriesInv_eq_pt z0, hf z0 hz0, map_zero]
      rw [heval_pull y x0 hx0v] at h0
      exact g.injective (h0.trans (map_zero g).symm)
    exact ⟨x0, hx0N, by change y.val = tw0 g x0.val; rw [hx0v]; exact (htw_invTw y.val).symm⟩
  let pushG (f : MvPolynomial (TcV.Z n) B) : MvPolynomial (TcV.Z n) B :=
    map g⁻¹.toRingHom (rename (fun ⟨b', i, j⟩ => (b', σ g⁻¹ i, σ g⁻¹ j)) (bind₁ (conjVars (d0 g)) f))
  have heval_push (x0 : (Matrix (Fin n) (Fin n) B)ˣ) (y : (Matrix (Fin n) (Fin n) B)ˣ)
      (hy : y.val = tw0 g x0.val) (f : MvPolynomial (TcV.Z n) B) :
      eval (TcV.pt x0.val x0.inv) (pushG f) = g⁻¹ (eval (TcV.pt y.val y.inv) f) := by
    unfold pushG
    have h1 : ∀ q : MvPolynomial (TcV.Z n) B,
        eval (TcV.pt x0.val x0.inv) (map g⁻¹.toRingHom q) =
        g⁻¹ (eval (fun z => g (TcV.pt x0.val x0.inv z)) q) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | mul_X u z hu =>
        simp only [map_mul, eval_X, map_X, hu]
        exact congrArg (g⁻¹ (eval (fun z => g (TcV.pt x0.val x0.inv z)) u) * ·)
          (g.symm_apply_apply _).symm
    rw [h1, eval_rename]
    have hgyi : RPar.ga σ g x0.inv = (RPar.ga σ g x0.val)⁻¹ := by
      rw [show x0.inv = x0.val⁻¹ from (TcV.un_inv x0).symm]
      exact RPar.ga_inv g x0.isUnit
    let uG : (Matrix (Fin n) (Fin n) B)ˣ :=
      ⟨RPar.ga σ g x0.val, RPar.ga σ g x0.inv,
        by rw [← ga_mul_eq, x0.val_inv, ga_one_eq],
        by rw [← ga_mul_eq, x0.inv_val, ga_one_eq]⟩
    have hcomp : ((fun z => g (TcV.pt x0.val x0.inv z)) ∘
        fun ⟨b', i, j⟩ => (b', σ g⁻¹ i, σ g⁻¹ j)) = TcV.pt uG.val uG.inv := by
      funext ⟨b', i, j⟩
      cases b' <;> simp [Function.comp_apply, TcV.pt, uG, RPar.ga_apply]
    rw [hcomp, eval_conjVars]
    have hyi : y.inv = (d0 g * uG * (d0 g)⁻¹).inv := by
      have hm1 : y.val * (d0 g * uG * (d0 g)⁻¹).inv = 1 := by
        rw [show y.val = (d0 g * uG * (d0 g)⁻¹).val from hy]
        exact (d0 g * uG * (d0 g)⁻¹).val_inv
      calc y.inv = y.inv * (y.val * (d0 g * uG * (d0 g)⁻¹).inv) := by rw [hm1, Matrix.mul_one]
        _ = (d0 g * uG * (d0 g)⁻¹).inv := by rw [← Matrix.mul_assoc, y.inv_val, Matrix.one_mul]
    rw [hy, hyi]; rfl
  have hN1_irred : ZIrreducible N1 := fun f1 f2 ⟨y1, hy1, hne1⟩ ⟨y2, hy2, hne2⟩ => by
    obtain ⟨z1, hz1, he1⟩ := hy1
    obtain ⟨z2, hz2, he2⟩ := hy2
    have hne1' : eval (entriesInv z1) (pushG f1) ≠ 0 := by
      rw [entriesInv_eq_pt, heval_push z1 y1 he1]; rw [entriesInv_eq_pt] at hne1
      exact fun h0 => hne1 (g⁻¹.injective (h0.trans (map_zero g⁻¹).symm))
    have hne2' : eval (entriesInv z2) (pushG f2) ≠ 0 := by
      rw [entriesInv_eq_pt, heval_push z2 y2 he2]; rw [entriesInv_eq_pt] at hne2
      exact fun h0 => hne2 (g⁻¹.injective (h0.trans (map_zero g⁻¹).symm))
    obtain ⟨z, hz, hn1, hn2⟩ := radSub_irred (hm.co b) (pushG f1) (pushG f2) ⟨z1, hz1, hne1'⟩ ⟨z2, hz2, hne2'⟩
    obtain ⟨yg, hygG, hygv⟩ := hact_G g z (radSub_le_parabSub e hz).1
    let y : (Matrix (Fin n) (Fin n) B)ˣ := d0 g * yg * (d0 g)⁻¹
    have hyv : y.val = tw0 g z.val := by change (d0 g).val * yg.val * (d0 g).inv = _; rw [hygv]
    rw [entriesInv_eq_pt, heval_push z y hyv] at hn1 hn2
    exact ⟨y, ⟨z, hz, hyv⟩,
      by rw [entriesInv_eq_pt]; exact fun h0 => hn1 (by rw [h0, map_zero]),
      by rw [entriesInv_eq_pt]; exact fun h0 => hn2 (by rw [h0, map_zero])⟩
  obtain ⟨_, hmax⟩ := radical_spec hm hreg hr h2 huniq hno2 ht b
  have hle : N1 ≤ N0 := hmax N1 ⟨hN1_le_P0, hN1_cl, hN1_irred, hN1_norm, hN1_unip⟩
  obtain ⟨yg, hygG, hygv⟩ := hact_G g x (radSub_le_parabSub e hx).1
  let y : (Matrix (Fin n) (Fin n) B)ˣ := d0 g * yg * (d0 g)⁻¹
  have hyv : y.val = tw0 g x.val := by change (d0 g).val * yg.val * (d0 g).inv = _; rw [hygv]
  exact ⟨y, hle ⟨x, hx, hyv⟩, hyv⟩

lemma average_cocharacter (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p] [Infinite F]
    (hm : Shape G w D) (hreg : Reg D h) (hr : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {α β : (B ≃ₐ[F] B) →* (TcV.X r ≃ₗ[ℤ] TcV.X r)}
    (hdeg_σ : ∀ g i, w (σ g i) = α g (w i))
    (hσ_α : ∀ g, σ g = 1 ↔ α g = 1)
    (hpair_αβ : ∀ g x y, TcV.pair (α g x) (β g y) = TcV.pair x y)
    (hα_ker : IsOpen (α.ker : Set (B ≃ₐ[F] B)))
    (hact_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, y.val = RPar.ga σ g x.val)
    (d : (B ≃ₐ[F] B) → G) (hloc : IsLocallyConstant d)
    (hcoc_tw : ∀ g k, ∀ x ∈ G,
      (d (g * k)).val.val * RPar.ga σ (g * k) x.val * (d (g * k)).val.inv =
      (d g).val.val * RPar.ga σ g ((d k).val.val * RPar.ga σ k x.val * (d k).val.inv) *
        (d g).val.inv)
    {a0 : (Matrix (Fin n) (Fin n) B)ˣ} (ha0 : a0 ∈ G)
    {b0 : TcV.X r} (hb0_ne : ∃ e ∈ D, TcV.pair e.1 b0 ≠ 0)
    (hP0_stab : ∀ g, ∀ x ∈ parabSub G (degree w b0), ∃ y ∈ parabSub G (degree w b0),
      y.val = a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * x.val * a0.inv) * (d g).val.inv) * a0.val) :
    let tw0 := fun g x => a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * x * a0.inv) * (d g).val.inv) * a0.val
    ∃ b : TcV.X r,
      (∃ e ∈ D, TcV.pair e.1 b ≠ 0) ∧
      Refines D b0 b ∧ Refines D b b0 ∧
      ∀ g, ∃ n_g ∈ radSub G (degree w b), ∀ c : Bˣ,
        tw0 g (WY.pt (degree w b) c) =
          n_g.val * WY.pt (degree w b) (Units.map g.toRingHom.toMonoidHom c) * n_g.inv := by
  classical
  intro tw0
  let P0 := parabSub G (degree w b0)
  let L0 := leviSub G (degree w b0)
  let e0 := degree w b0
  have hG := shape_geom hm
  have hga_T (g : B ≃ₐ[F] B) (z : TcV.X r) (c : Bˣ) :
      RPar.ga σ g (WY.pt (degree w z) c) =
        WY.pt (degree w (β g z)) (Units.map g.toRingHom.toMonoidHom c) := by
    ext i j
    simp only [RPar.ga_apply, WY.pt, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Units.val_zpow_eq_zpow_val]
      change g (c.val ^ degree w z (σ g⁻¹ i)) = (g c.val) ^ degree w (β g z) i
      rw [map_zpow₀]; congr 1
      change TcV.pair (w (σ g⁻¹ i)) z = TcV.pair (w i) (β g z)
      rw [hdeg_σ g⁻¹ i, ← hpair_αβ g (α g⁻¹ (w i)) z,
        show α g (α g⁻¹ (w i)) = (α g * α g⁻¹) (w i) from rfl, ← map_mul,
        mul_inv_cancel, map_one]; rfl
    · rw [if_neg ((σ g⁻¹).injective.ne hij), if_neg hij, map_zero]
  have hd0_ex (g : B ≃ₐ[F] B) :
      ∃ d0 ∈ G, ∀ x : Matrix (Fin n) (Fin n) B,
        tw0 g x = d0.val * RPar.ga σ g x * d0.inv := by
    obtain ⟨ag, hagG, hagv⟩ := hact_G g a0 ha0
    let d0 : (Matrix (Fin n) (Fin n) B)ˣ := a0⁻¹ * (d g).val * ag
    refine ⟨d0, G.mul_mem (G.mul_mem (G.inv_mem ha0) (d g).property) hagG, fun x => ?_⟩
    have hinv_ag : ag.inv = RPar.ga σ g a0.inv := by
      have hm1 : ag.val * RPar.ga σ g a0.inv = 1 := by rw [hagv, ← ga_mul_eq, a0.val_inv, ga_one_eq]
      calc ag.inv = ag.inv * (ag.val * RPar.ga σ g a0.inv) := by rw [hm1, Matrix.mul_one]
        _ = RPar.ga σ g a0.inv := by rw [← Matrix.mul_assoc, ag.inv_val, Matrix.one_mul]
    have hd0_inv : d0.inv = RPar.ga σ g a0.inv * (d g).val.inv * a0.val := by
      have : d0⁻¹ = ag⁻¹ * (d g).val⁻¹ * a0 := by dsimp [d0]; group
      change (d0⁻¹).val = _
      rw [this]; change ag.inv * (d g).val.inv * a0.val = _; rw [hinv_ag]
    change a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * x * a0.inv) * (d g).val.inv) * a0.val =
      (a0.inv * (d g).val.val * ag.val) * RPar.ga σ g x * d0.inv
    rw [ga_mul_eq, ga_mul_eq, ← hagv, hd0_inv]; simp only [Matrix.mul_assoc]
  let d0 (g : B ≃ₐ[F] B) : (Matrix (Fin n) (Fin n) B)ˣ := (hd0_ex g).choose
  have hd0_G (g : B ≃ₐ[F] B) : d0 g ∈ G := (hd0_ex g).choose_spec.1
  have htw0_eq (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) :
      tw0 g x = (d0 g).val * RPar.ga σ g x * (d0 g).inv := (hd0_ex g).choose_spec.2 x
  have htw0_mul (g : B ≃ₐ[F] B) (x y : Matrix (Fin n) (Fin n) B) :
      tw0 g (x * y) = tw0 g x * tw0 g y := by
    simp only [htw0_eq, ga_mul_eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (d0 g).inv (d0 g).val, (d0 g).inv_val, Matrix.one_mul]
  have htw0_one_mat (g : B ≃ₐ[F] B) : tw0 g 1 = 1 := by
    simp only [htw0_eq, ga_one_eq, Matrix.mul_one, (d0 g).val_inv]
  have htw0_coc (g k : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ G) :
      tw0 (g * k) x.val = tw0 g (tw0 k x.val) := by
    have h := hcoc_tw g k (a0 * x * a0⁻¹) (G.mul_mem (G.mul_mem ha0 hx) (G.inv_mem ha0))
    have hsimp : a0.val * (a0.inv * ((d k).val.val * RPar.ga σ k (a0.val * x.val * a0.inv) *
        (d k).val.inv) * a0.val) * a0.inv =
        (d k).val.val * RPar.ga σ k (a0.val * x.val * a0.inv) * (d k).val.inv := by
      simp only [Matrix.mul_assoc, a0.val_inv, Matrix.mul_one]
      rw [← Matrix.mul_assoc a0.val a0.inv, a0.val_inv, Matrix.one_mul]
    change a0.inv * ((d (g * k)).val.val * RPar.ga σ (g * k) (a0.val * x.val * a0.inv) *
      (d (g * k)).val.inv) * a0.val = _
    dsimp only [tw0]; rw [hsimp]
    exact congrArg (fun M => a0.inv * M * a0.val) h
  have htw0_one {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ G) : tw0 1 x.val = x.val := by
    have h1 := htw0_coc 1 1 hx; rw [mul_one] at h1
    rw [htw0_eq 1 x.val, RPar.ga_one] at h1
    have h2' : (d0 1).val * x.val * (d0 1).inv =
        (d0 1).val * ((d0 1).val * x.val * (d0 1).inv) * (d0 1).inv := by
      have h3 := htw0_eq 1 ((d0 1).val * x.val * (d0 1).inv); rw [RPar.ga_one] at h3
      exact h1.trans h3
    rw [htw0_eq 1 x.val, RPar.ga_one]
    have h4 := congrArg (fun M => (d0 1).inv * M * (d0 1).val) h2'
    simp only [Matrix.mul_assoc, (d0 1).inv_val, Matrix.mul_one] at h4
    rw [← Matrix.mul_assoc (d0 1).inv (d0 1).val, (d0 1).inv_val, Matrix.one_mul,
        ← Matrix.mul_assoc (d0 1).inv (d0 1).val, (d0 1).inv_val, Matrix.one_mul] at h4
    rw [Matrix.mul_assoc]; exact h4.symm
  have hP0_iff (g : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hxG : x ∈ G) :
      x ∈ P0 ↔ ∃ y ∈ P0, y.val = tw0 g x.val := by
    constructor
    · exact hP0_stab g x
    · rintro ⟨y, hyP0, hyv⟩
      obtain ⟨z, hzP0, hzv⟩ := hP0_stab g⁻¹ y hyP0
      have hzx : z = x := Units.ext (by
        rw [hzv, show a0.inv * ((d g⁻¹).val.val * RPar.ga σ g⁻¹ (a0.val * y.val * a0.inv) * (d g⁻¹).val.inv) * a0.val = tw0 g⁻¹ y.val from rfl, hyv, ← htw0_coc g⁻¹ g hxG, inv_mul_cancel, htw0_one hxG])
      exact hzx ▸ hzP0
  have hga_P (g : B ≃ₐ[F] B) (z : TcV.X r) {x : (Matrix (Fin n) (Fin n) B)ˣ} :
      (∀ i j, degree w z i < degree w z j → x.val i j = 0) ↔
      (∀ i j, degree w (β g z) i < degree w (β g z) j → RPar.ga σ g x.val i j = 0) := by
    have hdeg_eq (i : Fin n) : degree w (β g z) i = degree w z (σ g⁻¹ i) := by
      change TcV.pair (w i) (β g z) = TcV.pair (w (σ g⁻¹ i)) z
      rw [hdeg_σ g⁻¹ i, ← hpair_αβ g (α g⁻¹ (w i)) z,
        show α g (α g⁻¹ (w i)) = (α g * α g⁻¹) (w i) from rfl, ← map_mul,
        mul_inv_cancel, map_one]; rfl
    constructor
    · intro hx i j hij
      rw [RPar.ga_apply, hx _ _ (by rwa [← hdeg_eq i, ← hdeg_eq j]), map_zero]
    · intro hx i j hij
      have h0 := hx (σ g i) (σ g j) (by
        rw [hdeg_eq, hdeg_eq, show σ g⁻¹ (σ g i) = i by simp, show σ g⁻¹ (σ g j) = j by simp]
        exact hij)
      rw [RPar.ga_apply, show σ g⁻¹ (σ g i) = i by simp, show σ g⁻¹ (σ g j) = j by simp] at h0
      exact g.injective (h0.trans (map_zero g).symm)
  have hdecomp (g : B ≃ₐ[F] B) :
      ∃ (q s : (Matrix (Fin n) (Fin n) B)ˣ), q ∈ P0 ∧ WY.normal (TcV.pts G) s.val ∧ d0 g = q * s := by
    have hP0_sub : TcV.pts P0 ⊆ TcV.pts G := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.1, rfl⟩
    have hT_P0 : ∀ t, WY.T (TcV.pts G) t → t ∈ TcV.pts P0 := by
      rintro t ⟨⟨x, hx, rfl⟩, hd⟩
      exact ⟨x, ⟨hx, fun i j hij => hd i j (fun eq => hij.ne (congrArg _ eq))⟩, rfl⟩
    have hconj_T : ∀ t, WY.T (TcV.pts G) t → ((d0 g).inv)⁻¹ * t * (d0 g).inv ∈ TcV.pts P0 := by
      intro t htT
      obtain ⟨u, huG, huv⟩ := htT.1
      obtain ⟨ug, hugG, hugv⟩ := hact_G g⁻¹ u huG
      have hug_diag : ∀ i j : Fin n, i ≠ j → ug.val i j = 0 := fun i j hij => by
        have ht0 : u.val (σ g i) (σ g j) = 0 := huv.symm ▸ htT.2 (σ g i) (σ g j) ((σ g).injective.ne hij)
        rw [hugv, RPar.ga_apply, show σ g⁻¹⁻¹ = σ g by rw [inv_inv], ht0, map_zero]
      have hugP0 : ug ∈ P0 := ⟨hugG, fun i j hij => hug_diag i j (fun eq => hij.ne (congrArg _ eq))⟩
      obtain ⟨y, hyP0, hyv⟩ := hP0_stab g ug hugP0
      refine ⟨y, hyP0, ?_⟩
      rw [hyv, show a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * ug.val * a0.inv) * (d g).val.inv) * a0.val = tw0 g ug.val from rfl, htw0_eq g ug.val, hugv, ← RPar.ga_mul, mul_inv_cancel, RPar.ga_one, huv]
      rw [show (d0 g).inv = (d0 g).val⁻¹ from (TcV.un_inv (d0 g)).symm,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (d0 g).isUnit)]
    obtain ⟨sM, hsMP0, hnorm⟩ := WG.tori_conj (TcV.gd G) hm.irr hm.closed
      (RPar.Roots.torparam hm) (RPar.Roots.maxt hm) (TcV.pts P0) hP0_sub (TcV.gd P0)
      (closed_WG_iff P0 (parabSub_closed (ZClosed_of_WG G hm.closed) _)) hT_P0 (d0 g).inv
      ⟨(d0 g)⁻¹, G.inv_mem (hd0_G g), rfl⟩ hconj_T
    obtain ⟨s0, hs0P0, rfl⟩ := hsMP0
    refine ⟨s0, s0⁻¹ * d0 g, hs0P0, ?_, by group⟩
    have hnorm_inv : WY.normal (TcV.pts G) ((d0 g).inv * s0.val)⁻¹ := (TcV.gd G).norm_inv hnorm
    have heq : (s0⁻¹ * d0 g).val = ((d0 g).inv * s0.val)⁻¹ := by
      rw [show (d0 g).inv = (d0 g).val⁻¹ from (TcV.un_inv (d0 g)).symm, Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (d0 g).isUnit)]
      change s0.inv * (d0 g).val = s0.val⁻¹ * (d0 g).val
      rw [TcV.un_inv s0]
    rwa [heq]
  have hsame_normal (g : B ≃ₐ[F] B) (q s : (Matrix (Fin n) (Fin n) B)ˣ)
      (hqP0 : q ∈ P0) (hsN : WY.normal (TcV.pts G) s.val) (hd0_eq : d0 g = q * s)
      (z z' : TcV.X r) (hz1 : Refines D b0 z) (hz2 : Refines D z b0)
      (hzz' : ∀ c : Bˣ, s.val * WY.pt (degree w (β g z)) c * s.inv = WY.pt (degree w z') c) :
      ∀ x ∈ TcV.pts G, WN.High (degree w b0) 0 x ↔ WN.High (degree w z') 0 x := by
    have hPeq := parabSub_eq_of_refines hm hr h2 hz1 hz2
    obtain ⟨gs, hgsG, hgsv⟩ := hsN.1
    have hsG : s ∈ G := (Units.ext hgsv : gs = s) ▸ hgsG
    have hdet_s : IsUnit s.val.det := (Matrix.isUnit_iff_isUnit_det _).mp s.isUnit
    have hdet_si : IsUnit s.val⁻¹.det := isUnit_iff_exists_inv.mpr ⟨s.val.det, by
      rw [mul_comm, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ hdet_s, Matrix.det_one]⟩
    intro xM hxM
    rcases hxM with ⟨xg, hxgG, rfl⟩
    rw [high_iff, high_iff]
    let y : (Matrix (Fin n) (Fin n) B)ˣ := q * xg * q⁻¹
    have hyG : y ∈ G := G.mul_mem (G.mul_mem hqP0.1 hxgG) (G.inv_mem hqP0.1)
    have h1 : (∀ i j, e0 i < e0 j → xg.val i j = 0) ↔ y ∈ P0 := by
      constructor
      · intro h; exact P0.mul_mem (P0.mul_mem hqP0 ⟨hxgG, h⟩) (P0.inv_mem hqP0)
      · intro h; have := P0.mul_mem (P0.mul_mem (P0.inv_mem hqP0) h) hqP0
        exact (show q⁻¹ * y * q = xg by dsimp [y]; group) ▸ this |>.2
    rw [h1]
    constructor
    · intro hyP0
      obtain ⟨yg, hygP0, hygv⟩ := hP0_stab g⁻¹ y hyP0
      have hyg_z : ∀ i j, degree w z i < degree w z j → yg.val i j = 0 := (hPeq ▸ hygP0).2
      have hga_z : ∀ i j, degree w (β g z) i < degree w (β g z) j → RPar.ga σ g yg.val i j = 0 :=
        (hga_P g z).mp hyg_z
      have hconj_eq : s.inv * xg.val * s.val = RPar.ga σ g yg.val := by
        have ht1 : tw0 g yg.val = y.val := by
          rw [hygv, ← htw0_coc g g⁻¹ hyG, mul_inv_cancel, htw0_one hyG]
        rw [htw0_eq g yg.val, hd0_eq] at ht1
        have hdi : (q * s).inv = s.inv * q.inv :=
          congrArg Units.val (show (q * s)⁻¹ = s⁻¹ * q⁻¹ by group)
        change (q.val * s.val) * RPar.ga σ g yg.val * (q * s).inv = q.val * xg.val * q.inv at ht1
        rw [hdi] at ht1
        have := congrArg (fun M => s.inv * q.inv * M * q.val * s.val) ht1
        simp only [Matrix.mul_assoc, s.inv_val, Matrix.mul_one, q.inv_val] at this
        rw [show s.inv * (q.inv * (q.val * (xg.val * s.val))) =
            s.inv * (((q.inv * q.val) * xg.val) * s.val) by simp only [Matrix.mul_assoc],
          q.inv_val, Matrix.one_mul,
          show s.inv * (q.inv * (q.val * (s.val * RPar.ga σ g yg.val))) =
            (s.inv * ((q.inv * q.val) * s.val)) * RPar.ga σ g yg.val by simp only [Matrix.mul_assoc],
          q.inv_val, Matrix.one_mul, s.inv_val, Matrix.one_mul] at this
        rw [Matrix.mul_assoc]; exact this.symm
      have hAd := WC.high_conj (z := s.val⁻¹) hdet_si
        (fun c => by
          rw [Matrix.nonsing_inv_nonsing_inv _ hdet_s, show s.val⁻¹ = s.inv from TcV.un_inv s]
          calc s.inv * WY.pt (degree w z') c * s.val
            = s.inv * (s.val * WY.pt (degree w (β g z)) c * s.inv) * s.val := by rw [← hzz' c]
            _ = WY.pt (degree w (β g z)) c := by
                rw [Matrix.mul_assoc s.inv, Matrix.mul_assoc _ s.inv, s.inv_val, Matrix.mul_one,
                  ← Matrix.mul_assoc, s.inv_val, Matrix.one_mul])
        ((high_iff _ _).mpr (hconj_eq.symm ▸ hga_z))
      rw [Matrix.nonsing_inv_nonsing_inv _ hdet_s, show s.val⁻¹ = s.inv from TcV.un_inv s,
        show s.val * (s.inv * xg.val * s.val) * s.inv = xg.val by
          simp only [Matrix.mul_assoc, s.val_inv, Matrix.mul_one]
          rw [← Matrix.mul_assoc s.val s.inv, s.val_inv, Matrix.one_mul]] at hAd
      exact (high_iff _ _).mp hAd
    · intro hx_z'
      have hAd := WC.high_conj (z := s.val) hdet_s
        (fun c => by
          rw [show s.val⁻¹ = s.inv from TcV.un_inv s]; exact hzz' c)
        ((high_iff _ _).mpr hx_z')
      rw [show s.val⁻¹ = s.inv from TcV.un_inv s] at hAd
      obtain ⟨yg, hygG, hygv⟩ := hact_G g⁻¹ (s⁻¹ * xg * s) (G.mul_mem (G.mul_mem (G.inv_mem hsG) hxgG) hsG)
      have hyg_z : ∀ i j, degree w z i < degree w z j → yg.val i j = 0 := by
        apply (hga_P g z).mpr
        rw [hygv, ← RPar.ga_mul, mul_inv_cancel, RPar.ga_one]
        exact (high_iff _ _).mp hAd
      have hyg_P0 : yg ∈ P0 := by rw [show P0 = parabSub G (degree w b0) from rfl, hPeq]; exact ⟨hygG, hyg_z⟩
      obtain ⟨y', hy'P0, hy'v⟩ := hP0_stab g yg hyg_P0
      have hy'eq : y' = y := Units.ext (by
        rw [hy'v, show a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * yg.val * a0.inv) * (d g).val.inv) * a0.val = tw0 g yg.val from rfl, htw0_eq g yg.val, hygv, ← RPar.ga_mul, mul_inv_cancel, RPar.ga_one, hd0_eq]
        have hdi : (q * s).inv = s.inv * q.inv :=
          congrArg Units.val (show (q * s)⁻¹ = s⁻¹ * q⁻¹ by group)
        change (q.val * s.val) * (s.inv * xg.val * s.val) * (q * s).inv = q.val * xg.val * q.inv
        rw [hdi]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc s.val s.inv, s.val_inv, Matrix.one_mul,
          ← Matrix.mul_assoc s.val s.inv, s.val_inv, Matrix.one_mul])
      exact hy'eq ▸ hy'P0
  have hγ_ex (g : B ≃ₐ[F] B) :
      ∃ γg : TcV.X r, Refines D b0 γg ∧ Refines D γg b0 ∧
        ∀ c : Bˣ, blockMat e0 (tw0 g (WY.pt (degree w b0) c)) =
          WY.pt (degree w γg) (Units.map g.toRingHom.toMonoidHom c) := by
    obtain ⟨q, s, hqP0, hsN, hd0_eq⟩ := hdecomp g
    obtain ⟨γg, hγg⟩ := normal_co_X hm hsN (β g b0)
    have hsame := hsame_normal g q s hqP0 hsN hd0_eq b0 γg (fun _ _ h => h) (fun _ _ h => h) hγg
    have href1 : Refines D b0 γg := refines_of_sameP hm hr h2 ht hsame
    have href2 : Refines D γg b0 := refines_of_sameP hm hr h2 ht (fun x hx => (hsame x hx).symm)
    refine ⟨γg, href1, href2, fun c => ?_⟩
    obtain ⟨lq, hlqL0, hlqv, hlqi⟩ := blockMat_mem_G (hm.co b0) (ZClosed_of_WG G hm.closed) hqP0
    have htw_pt : tw0 g (WY.pt e0 c) =
        q.val * WY.pt (degree w γg) (Units.map g.toRingHom.toMonoidHom c) * q.inv := by
      rw [htw0_eq g, hga_T, hd0_eq]
      have hdi : (q * s).inv = s.inv * q.inv :=
        congrArg Units.val (show (q * s)⁻¹ = s⁻¹ * q⁻¹ by group)
      change (q.val * s.val) * _ * (q * s).inv = _
      rw [hdi, show q.val * s.val * WY.pt (degree w (β g b0)) (Units.map g.toRingHom.toMonoidHom c) * (s.inv * q.inv) = q.val * (s.val * WY.pt (degree w (β g b0)) (Units.map g.toRingHom.toMonoidHom c) * s.inv) * q.inv by simp only [Matrix.mul_assoc], hγg]
    have hqinv_hi : ∀ i j, e0 i < e0 j → q.inv i j = 0 := by
      rw [show q.inv = q.val⁻¹ from (TcV.un_inv q).symm]
      exact (high_iff e0 _).mp (((high_iff e0 _).mpr hqP0.2).inv q.isUnit)
    rw [htw_pt, blockMat_conj_diag e0 hqP0.2 hqinv_hi, ← hlqv, ← hlqi]
    have hcomm : lq.val * WY.pt (degree w γg) (Units.map g.toRingHom.toMonoidHom c) =
        WY.pt (degree w γg) (Units.map g.toRingHom.toMonoidHom c) * lq.val :=
      comm_diag_levi hm hr h2 ht href1 href2 _ hlqL0
    rw [hcomm, Matrix.mul_assoc, lq.val_inv, Matrix.mul_one]
  -- Find open E0 fixing α.ker, d, and entries of a0
  have hnh : ∀ᶠ g : B ≃ₐ[F] B in nhds 1,
      g ∈ α.ker ∧ d g = d 1 ∧ ∀ i j : Fin n, g (a0.val i j) = a0.val i j := by
    have h1 : ∀ᶠ g in nhds 1, g ∈ α.ker := hα_ker.mem_nhds α.ker.one_mem
    have h2' : ∀ᶠ g in nhds 1, d g = d 1 :=
      (hloc.isOpen_fiber (d 1)).mem_nhds rfl
    have h3 : ∀ i j : Fin n, ∀ᶠ g : B ≃ₐ[F] B in nhds 1, g (a0.val i j) = a0.val i j := fun i j =>
      (stabilizer_isOpen_of_isIntegral (K := F) (a0.val i j)).mem_nhds (Subgroup.one_mem _)
    filter_upwards [h1, h2', eventually_all.mpr fun i => eventually_all.mpr (h3 i)] with g hg1 hg2 hg3
    exact ⟨hg1, hg2, hg3⟩
  obtain ⟨E0, hE0fd, hE0fix⟩ := (krullTopology_mem_nhds_one_iff F B _).mp hnh
  letI : Fintype (RPar.Hom E0) := Fintype.ofFinite _
  let γ (g : B ≃ₐ[F] B) : TcV.X r := (hγ_ex g).choose
  have hγ_r1 (g : B ≃ₐ[F] B) : Refines D b0 (γ g) := (hγ_ex g).choose_spec.1
  have hγ_r2 (g : B ≃ₐ[F] B) : Refines D (γ g) b0 := (hγ_ex g).choose_spec.2.1
  have hγ_eq (g : B ≃ₐ[F] B) (c : Bˣ) :
      blockMat e0 (tw0 g (WY.pt e0 c)) =
        WY.pt (degree w (γ g)) (Units.map g.toRingHom.toMonoidHom c) :=
    (hγ_ex g).choose_spec.2.2 c
  have hblock_step (g k : B ≃ₐ[F] B) (c : Bˣ) :
      blockMat e0 (tw0 g (WY.pt (degree w (γ k)) c)) =
        WY.pt (degree w (γ (g * k))) (Units.map g.toRingHom.toMonoidHom c) := by
    let c' := Units.map k⁻¹.toRingHom.toMonoidHom c
    have hkc : Units.map k.toRingHom.toMonoidHom c' = c := Units.ext (by simp [c'])
    have hgk_c : Units.map (g * k).toRingHom.toMonoidHom c' =
        Units.map g.toRingHom.toMonoidHom c := Units.ext (by simp [c'])
    obtain ⟨pt0, hpt0G, hpt0v⟩ := hm.co b0 c'
    have htwk_P0 : ∃ y ∈ P0, y.val = tw0 k (WY.pt e0 c') := by
      rw [← hpt0v]
      exact hP0_stab k pt0 ⟨hpt0G, fun i j hij => by
        rw [hpt0v, WY.pt, Matrix.diagonal_apply_ne _ fun eq => hij.ne (congrArg _ eq)]⟩
    obtain ⟨yk, hykP0, hykv⟩ := htwk_P0
    have hblock_yk : blockMat e0 yk.val = WY.pt (degree w (γ k)) c := by
      rw [hykv, hγ_eq k c', hkc]
    obtain ⟨qk, sqk, hqkP0, hsqkN, hdk_eq⟩ := hdecomp k
    have htwk_fac : ∃ q ∈ P0, tw0 k (WY.pt e0 c') =
        q.val * WY.pt (degree w (γ k)) c * q.inv := by
      obtain ⟨_, hlq_eq, _⟩ := (show ∃ l ∈ L0, True ∧ True from ⟨1, L0.one_mem, trivial, trivial⟩)
      -- Use qk directly via normal_co_X uniqueness!
      obtain ⟨γk', hγk'⟩ := normal_co_X hm hsqkN (β k b0)
      have hsame' := hsame_normal k qk sqk hqkP0 hsqkN hdk_eq b0 γk' (fun _ _ h => h) (fun _ _ h => h) hγk'
      have h1' := refines_of_sameP hm hr h2 ht hsame'
      have h2' := refines_of_sameP hm hr h2 ht (fun x hx => (hsame' x hx).symm)
      have hγk'_eq : γk' = γ k := deg_eq_of_pt_eq hm fun u => by
        let u' := Units.map k⁻¹.toRingHom.toMonoidHom u
        have hku : Units.map k.toRingHom.toMonoidHom u' = u := Units.ext (by simp [u'])
        obtain ⟨lq, hlqL0, hlqv, hlqi⟩ := blockMat_mem_G (hm.co b0) (ZClosed_of_WG G hm.closed) hqkP0
        have hqi : ∀ i j, e0 i < e0 j → qk.inv i j = 0 := by
          rw [show qk.inv = qk.val⁻¹ from (TcV.un_inv qk).symm]
          exact (high_iff e0 _).mp (((high_iff e0 _).mpr hqkP0.2).inv qk.isUnit)
        have htw_u : tw0 k (WY.pt e0 u') = qk.val * WY.pt (degree w γk') u * qk.inv := by
          rw [htw0_eq k, hga_T, hku, hdk_eq]
          have hdi : (qk * sqk).inv = sqk.inv * qk.inv :=
            congrArg Units.val (show (qk * sqk)⁻¹ = sqk⁻¹ * qk⁻¹ by group)
          change (qk.val * sqk.val) * _ * (qk * sqk).inv = _
          rw [hdi, show qk.val * sqk.val * WY.pt (degree w (β k b0)) u * (sqk.inv * qk.inv) = qk.val * (sqk.val * WY.pt (degree w (β k b0)) u * sqk.inv) * qk.inv by simp only [Matrix.mul_assoc], hγk']
        have hbl := hγ_eq k u'
        rw [hku, htw_u, blockMat_conj_diag e0 hqkP0.2 hqi, ← hlqv, ← hlqi] at hbl
        have hc := comm_diag_levi hm hr h2 ht h1' h2' u hlqL0
        rw [hc, Matrix.mul_assoc, lq.val_inv, Matrix.mul_one] at hbl
        exact hbl
      refine ⟨qk, hqkP0, ?_⟩
      rw [htw0_eq k, hga_T, hkc, hdk_eq]
      have hdi : (qk * sqk).inv = sqk.inv * qk.inv :=
        congrArg Units.val (show (qk * sqk)⁻¹ = sqk⁻¹ * qk⁻¹ by group)
      change (qk.val * sqk.val) * _ * (qk * sqk).inv = _
      rw [hdi, show qk.val * sqk.val * WY.pt (degree w (β k b0)) c * (sqk.inv * qk.inv) = qk.val * (sqk.val * WY.pt (degree w (β k b0)) c * sqk.inv) * qk.inv by simp only [Matrix.mul_assoc], hγk', hγk'_eq]
    obtain ⟨q, hqP0, hq_eq⟩ := htwk_fac
    obtain ⟨gq, hgqP0, hgqv⟩ := hP0_stab g q hqP0
    have htw_gq_hi : ∀ i j, e0 i < e0 j → gq.inv i j = 0 := by
      rw [show gq.inv = gq.val⁻¹ from (TcV.un_inv gq).symm]
      exact (high_iff e0 _).mp (((high_iff e0 _).mpr hgqP0.2).inv gq.isUnit)
    obtain ⟨lg, hlgL0, hlgv, hlgi⟩ := blockMat_mem_G (hm.co b0) (ZClosed_of_WG G hm.closed) hgqP0
    obtain ⟨ptγ, hptγG, hptγv⟩ := hm.co (γ k) c
    have hptγP0 : ptγ ∈ P0 := by
      have hpeq := parabSub_eq_of_refines hm hr h2 (hγ_r1 k) (hγ_r2 k)
      rw [show P0 = parabSub G (degree w b0) from rfl, hpeq]
      exact ⟨hptγG, fun i j hij => by rw [hptγv, WY.pt, Matrix.diagonal_apply_ne _ fun eq => hij.ne (congrArg _ eq)]⟩
    obtain ⟨gy, hgyP0, hgyv⟩ := hP0_stab g ptγ hptγP0
    have hcoc_eq : tw0 (g * k) (WY.pt e0 c') = gq.val * gy.val * gq.inv := by
      rw [← hpt0v, htw0_coc g k hpt0G, hpt0v, hq_eq, htw0_mul, htw0_mul, show tw0 g q.val = gq.val from hgqv.symm, ← hptγv, show tw0 g ptγ.val = gy.val from hgyv.symm]
      have hqi_eq : tw0 g q.inv = gq.inv := by
        have hm1 : gq.val * tw0 g q.inv = 1 := by rw [show gq.val = tw0 g q.val from hgqv, ← htw0_mul, q.val_inv, htw0_one_mat]
        calc tw0 g q.inv = gq.inv * (gq.val * tw0 g q.inv) := by rw [← Matrix.mul_assoc, gq.inv_val, Matrix.one_mul]
          _ = gq.inv := by rw [hm1, Matrix.mul_one]
      rw [hqi_eq]
    have hbl_eq : WY.pt (degree w (γ (g * k))) (Units.map g.toRingHom.toMonoidHom c) =
        lg.val * blockMat e0 gy.val * lg.inv := by
      rw [← hgk_c, ← hγ_eq (g * k) c', hcoc_eq]
      have h1 : ∀ i j, e0 i < e0 j → (gq.val * gy.val) i j = 0 := fun i j hij => by
        rw [show gq.val * gy.val = (gq * gy).val from rfl]; exact (P0.mul_mem hgqP0 hgyP0).2 i j hij
      rw [blockMat_mul e0 h1 htw_gq_hi, blockMat_mul e0 hgqP0.2 hgyP0.2, ← hlgv, ← hlgi]
    have hcomm := comm_diag_levi hm hr h2 ht (hγ_r1 (g * k)) (hγ_r2 (g * k))
      (Units.map g.toRingHom.toMonoidHom c) (L0.inv_mem hlgL0)
    have hfinal : blockMat e0 gy.val = WY.pt (degree w (γ (g * k))) (Units.map g.toRingHom.toMonoidHom c) := by
      calc blockMat e0 gy.val
        = lg.inv * (lg.val * blockMat e0 gy.val * lg.inv) * lg.val := by
            simp only [Matrix.mul_assoc, lg.inv_val, Matrix.mul_one]
            rw [← Matrix.mul_assoc lg.inv lg.val, lg.inv_val, Matrix.one_mul]
        _ = lg.inv * WY.pt (degree w (γ (g * k))) (Units.map g.toRingHom.toMonoidHom c) * lg.val := by rw [← hbl_eq]
        _ = WY.pt (degree w (γ (g * k))) (Units.map g.toRingHom.toMonoidHom c) := by
            have hc : lg.inv * WY.pt (degree w (γ (g * k))) (Units.map g.toRingHom.toMonoidHom c) =
                WY.pt (degree w (γ (g * k))) (Units.map g.toRingHom.toMonoidHom c) * lg.inv := hcomm
            rw [hc, Matrix.mul_assoc, lg.inv_val, Matrix.mul_one]
    rw [← hptγv, show tw0 g ptγ.val = gy.val from hgyv.symm]; exact hfinal
  have hγ_relab (g : B ≃ₐ[F] B) (a : RPar.Hom E0) :
      γ (g * RPar.rep E0 a) = γ (RPar.rep E0 (RPar.relab E0 g a)) := by
    let b' := RPar.rep E0 (RPar.relab E0 g a)
    let u := b'⁻¹ * (g * RPar.rep E0 a)
    have hu_fix : u ∈ E0.fixingSubgroup := by
      apply (E0.mem_fixingSubgroup_iff _).mpr; intro z hz
      have eq : b' z = g (RPar.rep E0 a z) := by
        change RPar.rep E0 (RPar.relab E0 g a) (⟨z, hz⟩ : E0).val = g (RPar.rep E0 a (⟨z, hz⟩ : E0).val)
        rw [RPar.rep_val, RPar.rep_val]; rfl
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← eq]; exact b'.symm_apply_apply _
    obtain ⟨huα, hud, hua0⟩ := hE0fix hu_fix
    have huσ : σ u = 1 := (hσ_α u).mpr huα
    have huβ : β u = 1 := LinearEquiv.ext fun z =>
      by
        have hall (x : TcV.X r) : TcV.pair x (β u z) = TcV.pair x z := by
          have := hpair_αβ u x z; rw [show α u = 1 from huα] at this; exact this
        funext m; have := hall (Pi.single m 1); simpa [TcV.pair, Pi.single_apply] using this
    apply deg_eq_of_pt_eq hm; intro c
    let c' := Units.map (b' * u)⁻¹.toRingHom.toMonoidHom c
    have hbu_c : Units.map (b' * u).toRingHom.toMonoidHom c' = c := Units.ext (by simp [c'])
    let cu := Units.map u.toRingHom.toMonoidHom c'
    have hbc : Units.map b'.toRingHom.toMonoidHom cu = c := Units.ext (by simp [c', cu])
    have hbu_eq : b' * u = g * RPar.rep E0 a := mul_inv_cancel_left b' _
    have hpt_u : tw0 u (WY.pt e0 c') = WY.pt e0 cu := by
      obtain ⟨pt0, hpt0G, hpt0v⟩ := hm.co b0 c'
      have hga_pt : RPar.ga σ u (WY.pt e0 c') = WY.pt e0 cu := by
        rw [hga_T, huβ]; rfl
      have ha0_fix : RPar.ga σ u a0.val = a0.val := by
        ext i j; rw [RPar.ga_apply, show σ u⁻¹ = 1 by rw [map_inv, huσ, inv_one]]; exact hua0 i j
      have ha0i_fix : RPar.ga σ u a0.inv = a0.inv := by
        have hm1 : a0.val * RPar.ga σ u a0.inv = 1 := by
          rw [← ha0_fix, ← ga_mul_eq, a0.val_inv, ga_one_eq]
        calc RPar.ga σ u a0.inv = a0.inv * (a0.val * RPar.ga σ u a0.inv) := by rw [← Matrix.mul_assoc, a0.inv_val, Matrix.one_mul]
          _ = a0.inv := by rw [hm1, Matrix.mul_one]
      have hd1_tw (M : Matrix (Fin n) (Fin n) B) :
          a0.inv * ((d 1).val.val * (a0.val * M * a0.inv) * (d 1).val.inv) * a0.val = tw0 1 M := by
        dsimp only [tw0]; rw [RPar.ga_one]
      have hstep : tw0 u (WY.pt e0 c') =
          a0.inv * ((d 1).val.val * (a0.val * WY.pt e0 cu * a0.inv) * (d 1).val.inv) * a0.val := by
        dsimp only [tw0]; rw [hud, ga_mul_eq, ga_mul_eq, ha0_fix, ha0i_fix, hga_pt]
      rw [hstep, hd1_tw]
      obtain ⟨ptcu, hptcuG, hptcuv⟩ := hm.co b0 cu
      rw [← hptcuv, htw0_one hptcuG, hptcuv]
    have hL : WY.pt (degree w (γ (g * RPar.rep E0 a))) c =
        blockMat e0 (tw0 (b' * u) (WY.pt e0 c')) := by
      rw [← hbu_eq, ← hbu_c, ← hγ_eq (b' * u) c']
    have hR : blockMat e0 (tw0 (b' * u) (WY.pt e0 c')) = WY.pt (degree w (γ b')) c := by
      obtain ⟨pt0, hpt0G, hpt0v⟩ := hm.co b0 c'
      rw [← hpt0v, htw0_coc b' u hpt0G, hpt0v, hpt_u, hγ_eq b' cu, hbc]
    exact hL.trans hR
  let b : TcV.X r := ∑ a : RPar.Hom E0, γ (RPar.rep E0 a)
  have hpair_b (d' : TcV.X r × TcV.X r) :
      TcV.pair d'.1 b = ∑ a : RPar.Hom E0, TcV.pair d'.1 (γ (RPar.rep E0 a)) := by
    have : ∀ s : Finset (RPar.Hom E0), TcV.pair d'.1 (∑ a ∈ s, γ (RPar.rep E0 a)) =
        ∑ a ∈ s, TcV.pair d'.1 (γ (RPar.rep E0 a)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [TcV.pair]
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add_r, ih]
    exact this Finset.univ
  have href_b0_b : Refines D b0 b := fun d' hd hlt => by
    rw [hpair_b]
    exact Finset.sum_neg (fun a _ => hγ_r1 (RPar.rep E0 a) d' hd hlt)
      (by have : Nonempty (RPar.Hom E0) := ⟨E0.val⟩; exact Finset.univ_nonempty)
  have href_b_b0 : Refines D b b0 := fun d' hd hlt => by
    rw [hpair_b] at hlt
    by_contra! hge
    have hnn : ∀ a : RPar.Hom E0, 0 ≤ TcV.pair d'.1 (γ (RPar.rep E0 a)) := fun a => by
      by_contra! hneg; have := hγ_r2 (RPar.rep E0 a) d' hd hneg; omega
    linarith [Finset.sum_nonneg (s := Finset.univ) fun a _ => hnn a]
  have hb_ne : ∃ e ∈ D, TcV.pair e.1 b ≠ 0 := by
    obtain ⟨e, heD, hene⟩ := hb0_ne
    rcases lt_or_gt_of_ne hene with hlt | hgt
    · exact ⟨e, heD, (href_b0_b e heD hlt).ne⟩
    · exact ⟨e, heD, (href_b0_b.pos hr h2 heD hgt).ne'⟩
  have hPeq_b : P0 = parabSub G (degree w b) := parabSub_eq_of_refines hm hr h2 href_b0_b href_b_b0
  have hNeq_b : radSub G e0 = radSub G (degree w b) :=
    radSub_eq_of_parab_eq hm hreg hr h2 huniq hno2 ht hPeq_b
  refine ⟨b, hb_ne, href_b0_b, href_b_b0, fun g => ?_⟩
  have hpt_sum (S : Finset (RPar.Hom E0)) (f : RPar.Hom E0 → TcV.X r) (c : Bˣ) :
      WY.pt (degree w (∑ a ∈ S, f a)) c =
        Matrix.diagonal (fun i => ((∏ a ∈ S, c ^ degree w (f a) i : Bˣ) : B)) := by
    ext i j; simp only [WY.pt, Matrix.diagonal_apply]
    split_ifs
    · congr 1
      have hdeg_s : degree w (∑ a ∈ S, f a) i = ∑ a ∈ S, degree w (f a) i := by
        induction S using Finset.induction_on with
        | empty => simp [degree, TcV.pair]
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (pair_add_r _ _ _).trans (by dsimp only [degree] at ih ⊢; rw [ih])
      rw [hdeg_s, prod_zpow_sum]
    · rfl
  have hdiag_split (S : Finset (RPar.Hom E0)) (a : RPar.Hom E0) (ha : a ∉ S)
      (f : RPar.Hom E0 → TcV.X r) (c : Bˣ) :
      Matrix.diagonal (fun i => ((∏ x ∈ insert a S, c ^ degree w (f x) i : Bˣ) : B)) =
      WY.pt (degree w (f a)) c *
        Matrix.diagonal (fun i => ((∏ x ∈ S, c ^ degree w (f x) i : Bˣ) : B)) := by
    ext i j; simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Finset.prod_insert ha, Units.val_mul]
  have hblock_b (c : Bˣ) :
      blockMat e0 (tw0 g (WY.pt (degree w b) c)) =
        WY.pt (degree w b) (Units.map g.toRingHom.toMonoidHom c) := by
    have hprod_bl (S : Finset (RPar.Hom E0)) :
        blockMat e0 (tw0 g (WY.pt (degree w (∑ a ∈ S, γ (RPar.rep E0 a))) c)) =
        Matrix.diagonal (fun i => ((∏ a ∈ S, (Units.map g.toRingHom.toMonoidHom c) ^
          degree w (γ (g * RPar.rep E0 a)) i : Bˣ) : B)) := by
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, show WY.pt (degree w 0) c = 1 by
          ext i j; simp [WY.pt, degree, TcV.pair, Matrix.one_apply],
          htw0_one_mat, blockMat_one]; ext i j; simp [Matrix.one_apply]
      | @insert a S ha ih =>
        have hhi_u (z : TcV.X r) : ∀ i j, e0 i < e0 j → tw0 g (WY.pt (degree w z) c) i j = 0 := by
          intro i j hij
          obtain ⟨ptz, hptzG, hptzv⟩ := hm.co z c
          have hptzP0 : ptz ∈ P0 := ⟨hptzG, fun i' j' hij' => by
            rw [hptzv, WY.pt, Matrix.diagonal_apply_ne _ fun eq => hij'.ne (congrArg _ eq)]⟩
          obtain ⟨y, hyP0, hyv⟩ := hP0_stab g ptz hptzP0
          have hyv' : y.val = tw0 g ptz.val := hyv
          rw [← hptzv, ← hyv']; exact hyP0.2 i j hij
        rw [Finset.sum_insert ha]
        have hadd_pt : WY.pt (degree w (γ (RPar.rep E0 a) + ∑ x ∈ S, γ (RPar.rep E0 x))) c =
            WY.pt (degree w (γ (RPar.rep E0 a))) c *
              WY.pt (degree w (∑ x ∈ S, γ (RPar.rep E0 x))) c := by
          have hsum_ins := hpt_sum (insert a S) (fun x => γ (RPar.rep E0 x)) c
          rw [Finset.sum_insert ha] at hsum_ins
          rw [hsum_ins, hdiag_split S a ha _ c, ← hpt_sum S _ c]
        rw [show WY.pt (degree w (γ (RPar.rep E0 a) + ∑ x ∈ S, γ (RPar.rep E0 x))) c = _ from hadd_pt,
          htw0_mul, blockMat_mul e0 (hhi_u _) (hhi_u _), hblock_step, ih,
          ← hdiag_split S a ha (fun x => γ (g * RPar.rep E0 x)) (Units.map g.toRingHom.toMonoidHom c)]
    rw [show b = ∑ a : RPar.Hom E0, γ (RPar.rep E0 a) from rfl, hprod_bl]
    ext i j; simp only [WY.pt, Matrix.diagonal_apply]
    split_ifs
    · congr 1
      have hdeg_s : degree w (∑ a : RPar.Hom E0, γ (RPar.rep E0 a)) i =
          ∑ a : RPar.Hom E0, degree w (γ (RPar.rep E0 a)) i := by
        have haux : ∀ S : Finset (RPar.Hom E0), degree w (∑ a ∈ S, γ (RPar.rep E0 a)) i =
            ∑ a ∈ S, degree w (γ (RPar.rep E0 a)) i := fun S => by
          induction S using Finset.induction_on with
          | empty => simp [degree, TcV.pair]
          | @insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (pair_add_r _ _ _).trans (by dsimp only [degree] at ih ⊢; rw [ih])
        exact haux Finset.univ
      rw [hdeg_s, prod_zpow_sum]
      exact congrArg (fun m : ℤ => (Units.map g.toRingHom.toMonoidHom c) ^ m)
        (Fintype.sum_equiv (RPar.relab E0 g) _ _ fun a => by rw [hγ_relab g a])
    · rfl
  obtain ⟨q, s, hqP0, hsN, hd0_eq⟩ := hdecomp g
  obtain ⟨b', hb'⟩ := normal_co_X hm hsN (β g b)
  have hsame_b := hsame_normal g q s hqP0 hsN hd0_eq b b' href_b0_b href_b_b0 hb'
  have hb'_r1 : Refines D b0 b' := refines_of_sameP hm hr h2 ht hsame_b
  have hb'_r2 : Refines D b' b0 := refines_of_sameP hm hr h2 ht (fun x hx => (hsame_b x hx).symm)
  obtain ⟨lq, hlqL0, hlqv, hlqi⟩ := blockMat_mem_G (hm.co b0) (ZClosed_of_WG G hm.closed) hqP0
  have hqi : ∀ i j, e0 i < e0 j → q.inv i j = 0 := by
    rw [show q.inv = q.val⁻¹ from (TcV.un_inv q).symm]
    exact (high_iff e0 _).mp (((high_iff e0 _).mpr hqP0.2).inv q.isUnit)
  have hb'_eq_b : b' = b := deg_eq_of_pt_eq hm fun u => by
    let u' := Units.map g⁻¹.toRingHom.toMonoidHom u
    have hgu : Units.map g.toRingHom.toMonoidHom u' = u := Units.ext (by simp [u'])
    have htw_u : tw0 g (WY.pt (degree w b) u') = q.val * WY.pt (degree w b') u * q.inv := by
      rw [htw0_eq g, hga_T, hgu, hd0_eq]
      have hdi : (q * s).inv = s.inv * q.inv :=
        congrArg Units.val (show (q * s)⁻¹ = s⁻¹ * q⁻¹ by group)
      change (q.val * s.val) * _ * (q * s).inv = _
      rw [hdi, show q.val * s.val * WY.pt (degree w (β g b)) u * (s.inv * q.inv) = q.val * (s.val * WY.pt (degree w (β g b)) u * s.inv) * q.inv by simp only [Matrix.mul_assoc], hb']
    have hbl := hblock_b u'
    rw [hgu, htw_u, blockMat_conj_diag e0 hqP0.2 hqi, ← hlqv, ← hlqi] at hbl
    have hc := comm_diag_levi hm hr h2 ht hb'_r1 hb'_r2 u hlqL0
    rw [hc, Matrix.mul_assoc, lq.val_inv, Matrix.mul_one] at hbl
    exact hbl
  let n_g : (Matrix (Fin n) (Fin n) B)ˣ := q * lq⁻¹
  have hng_N0 : n_g ∈ radSub G e0 := by
    refine ⟨G.mul_mem hqP0.1 (G.inv_mem hlqL0.1), fun i j hij => ?_⟩
    rcases eq_or_lt_of_le hij with heq | hlt
    · have h1 := congrArg (fun M => M i j) (show blockMat e0 n_g.val = 1 by
        change blockMat e0 (q.val * lq.inv) = 1
        have hlqi_hi : ∀ a c', e0 a < e0 c' → lq.inv a c' = 0 := by
          rw [show lq.inv = lq.val⁻¹ from (TcV.un_inv lq).symm]
          exact (high_iff e0 _).mp (((high_iff e0 _).mpr fun a c' h => hlqL0.2 a c' h.ne).inv lq.isUnit)
        rw [blockMat_mul e0 hqP0.2 hlqi_hi, ← hlqv]
        have : blockMat e0 lq.inv = lq.inv := by
          ext a c'; simp only [blockMat, Matrix.of_apply]; split_ifs with h
          · rfl
          · exact Eq.symm (by
              have hq' := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a c') hlqi
              dsimp only [blockMat, Matrix.of_apply, e0] at hq' ⊢
              rw [hq', if_neg h])
        rw [this, lq.val_inv])
      simpa [blockMat, heq] using h1
    · change (q * lq⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) B) i j
      rw [Matrix.one_apply_ne fun eq => hlt.ne (congrArg e0 eq)]
      exact (P0.mul_mem hqP0 (P0.inv_mem ⟨hlqL0.1, fun a c' h => hlqL0.2 a c' h.ne⟩)).2 i j hlt
  refine ⟨n_g, hNeq_b ▸ hng_N0, fun c => ?_⟩
  rw [htw0_eq g, hga_T, hd0_eq]
  have hdi : (q * s).inv = s.inv * q.inv :=
    congrArg Units.val (show (q * s)⁻¹ = s⁻¹ * q⁻¹ by group)
  change (q.val * s.val) * _ * (q * s).inv = _
  rw [hdi, show q.val * s.val * WY.pt (degree w (β g b)) (Units.map g.toRingHom.toMonoidHom c) * (s.inv * q.inv) = q.val * (s.val * WY.pt (degree w (β g b)) (Units.map g.toRingHom.toMonoidHom c) * s.inv) * q.inv by simp only [Matrix.mul_assoc], hb', hb'_eq_b]
  have hq_fac : q = n_g * lq := by dsimp [n_g]; group
  have hq_val : q.val = n_g.val * lq.val := congrArg Units.val hq_fac
  have hq_inv : q.inv = lq.inv * n_g.inv :=
    congrArg Units.val (show q⁻¹ = lq⁻¹ * n_g⁻¹ by rw [hq_fac]; group)
  rw [hq_val, hq_inv]
  have hc : lq.val * WY.pt (degree w b) (Units.map g.toRingHom.toMonoidHom c) =
      WY.pt (degree w b) (Units.map g.toRingHom.toMonoidHom c) * lq.val :=
    comm_diag_levi hm hr h2 ht href_b0_b href_b_b0 _ hlqL0
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc lq.val, hc, Matrix.mul_assoc, ← Matrix.mul_assoc lq.val lq.inv,
    lq.val_inv, Matrix.one_mul]

lemma kill_unip_cocycle (p : ℕ) [Fact p.Prime] [CharP F p] [CharP B p] [Infinite F]
    (hm : Shape G w D) (hreg : Reg D h) (hr : Refl D) (h2 : Two D)
    (huniq : ∀ d ∈ D, ∀ e ∈ D, (d.1 = e.1 ∨ d.2 = e.2) → d = e)
    (hno2 : ∀ d ∈ D, ∀ e ∈ D, e.1 ≠ (2 : ℤ) • d.1 ∧ e.2 ≠ (2 : ℤ) • d.2)
    {T : TorusChart r G} (ht : ∀ t, (T.t t).val = TcV.T w t)
    {α β : (B ≃ₐ[F] B) →* (TcV.X r ≃ₗ[ℤ] TcV.X r)}
    (hσ_α : ∀ g, σ g = 1 ↔ α g = 1)
    (hα_ker : IsOpen (α.ker : Set (B ≃ₐ[F] B)))
    (hact_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, y.val = RPar.ga σ g x.val)
    (d : (B ≃ₐ[F] B) → G) (hloc : IsLocallyConstant d)
    (hsep_tw : ∀ g, ∀ x ∈ G, RPar.sep F x.val →
      RPar.sep F ((d g).val.val * RPar.ga σ g x.val * (d g).val.inv))
    (hcoc_tw : ∀ g k, ∀ x ∈ G,
      (d (g * k)).val.val * RPar.ga σ (g * k) x.val * (d (g * k)).val.inv =
      (d g).val.val * RPar.ga σ g ((d k).val.val * RPar.ga σ k x.val * (d k).val.inv) *
        (d g).val.inv)
    {a0 : (Matrix (Fin n) (Fin n) B)ˣ} (ha0 : a0 ∈ G) (ha0_sep : RPar.sep F a0.val)
    (b : TcV.X r)
    (hP0_stab : ∀ g, ∀ x ∈ parabSub G (degree w b), ∃ y ∈ parabSub G (degree w b),
      y.val = a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * x.val * a0.inv) * (d g).val.inv) * a0.val)
    (hfix_b : let tw0 := fun g x => a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * x * a0.inv) * (d g).val.inv) * a0.val
      ∀ g, ∃ n_g ∈ radSub G (degree w b), ∀ c : Bˣ,
        tw0 g (WY.pt (degree w b) c) =
          n_g.val * WY.pt (degree w b) (Units.map g.toRingHom.toMonoidHom c) * n_g.inv) :
    let tw := fun g x => (d g).val.val * RPar.ga σ g x * (d g).val.inv
    ∃ a ∈ G, RPar.sep F a.val ∧
      (∀ x ∈ G, x ∈ parabSub G (degree w b) ↔ a0⁻¹ * (a * x * a⁻¹) * a0 ∈ parabSub G (degree w b)) ∧
      (∃ v ∈ radSub G (degree w b), a = a0 * v ∧
        ∀ t : Fˣ,
          let z := a.val * WY.pt (degree w b) (Units.map (algebraMap F B).toMonoidHom t) * a.inv
          RPar.sep F z ∧ ∀ g, tw g z = z) := by
  classical
  intro tw
  let e := degree w b
  let N0 := radSub G e
  let P0 := parabSub G e
  let tw0 := fun g x => a0.inv * tw g (a0.val * x * a0.inv) * a0.val
  let z (g : B ≃ₐ[F] B) : (Matrix (Fin n) (Fin n) B)ˣ := (hfix_b g).choose
  have hzN (g : B ≃ₐ[F] B) : z g ∈ N0 := (hfix_b g).choose_spec.1
  have hz_eq (g : B ≃ₐ[F] B) (c : Bˣ) :
      tw0 g (WY.pt e c) = (z g).val * WY.pt e (Units.map g.toRingHom.toMonoidHom c) * (z g).inv :=
    (hfix_b g).choose_spec.2 c
  have hd0_ex (g : B ≃ₐ[F] B) :
      ∃ d0 ∈ G, ∀ x : Matrix (Fin n) (Fin n) B,
        tw0 g x = d0.val * RPar.ga σ g x * d0.inv := by
    obtain ⟨ag, hagG, hagv⟩ := hact_G g a0 ha0
    let d0 : (Matrix (Fin n) (Fin n) B)ˣ := a0⁻¹ * (d g).val * ag
    refine ⟨d0, G.mul_mem (G.mul_mem (G.inv_mem ha0) (d g).property) hagG, fun x => ?_⟩
    have hinv_ag : ag.inv = RPar.ga σ g a0.inv := by
      have hm1 : ag.val * RPar.ga σ g a0.inv = 1 := by rw [hagv, ← ga_mul_eq, a0.val_inv, ga_one_eq]
      calc ag.inv = ag.inv * (ag.val * RPar.ga σ g a0.inv) := by rw [hm1, Matrix.mul_one]
        _ = RPar.ga σ g a0.inv := by rw [← Matrix.mul_assoc, ag.inv_val, Matrix.one_mul]
    have hd0_inv : d0.inv = RPar.ga σ g a0.inv * (d g).val.inv * a0.val := by
      have : d0⁻¹ = ag⁻¹ * (d g).val⁻¹ * a0 := by dsimp [d0]; group
      change (d0⁻¹).val = _; rw [this]; change ag.inv * (d g).val.inv * a0.val = _; rw [hinv_ag]
    change a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * x * a0.inv) * (d g).val.inv) * a0.val =
      (a0.inv * (d g).val.val * ag.val) * RPar.ga σ g x * d0.inv
    rw [ga_mul_eq, ga_mul_eq, ← hagv, hd0_inv]; simp only [Matrix.mul_assoc]
  let d0 (g : B ≃ₐ[F] B) : (Matrix (Fin n) (Fin n) B)ˣ := (hd0_ex g).choose
  have hd0_G (g : B ≃ₐ[F] B) : d0 g ∈ G := (hd0_ex g).choose_spec.1
  have htw0_eq (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) :
      tw0 g x = (d0 g).val * RPar.ga σ g x * (d0 g).inv := (hd0_ex g).choose_spec.2 x
  have hz_uniq (g : B ≃ₐ[F] B) {u : (Matrix (Fin n) (Fin n) B)ˣ} (huN : u ∈ N0)
      (hu : ∀ c : Bˣ, tw0 g (WY.pt e c) =
        u.val * WY.pt e (Units.map g.toRingHom.toMonoidHom c) * u.inv) : u = z g := by
    let w0 := (z g)⁻¹ * u
    have hw0N : w0 ∈ N0 := N0.mul_mem (N0.inv_mem (hzN g)) huN
    have hcomm (c : Bˣ) : w0.val * WY.pt e c = WY.pt e c * w0.val := by
      let c' := Units.map g⁻¹.toRingHom.toMonoidHom c
      have hgc : Units.map g.toRingHom.toMonoidHom c' = c := Units.ext (by simp [c'])
      have h1 := (hz_eq g c').symm.trans (hu c')
      rw [hgc] at h1
      calc (z g).inv * u.val * WY.pt e c
        = (z g).inv * (u.val * WY.pt e c * u.inv) * u.val := by
            simp only [Matrix.mul_assoc, u.inv_val, Matrix.mul_one]
        _ = (z g).inv * ((z g).val * WY.pt e c * (z g).inv) * u.val := by rw [← h1]
        _ = WY.pt e c * ((z g).inv * u.val) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (z g).inv (z g).val, (z g).inv_val, Matrix.one_mul]
    have hw0_1 : w0 = 1 := Units.ext (by
      ext i j
      by_cases hle : e i ≤ e j
      · exact hw0N.2 i j hle
      · have hne : e i ≠ e j := by omega
        by_contra hwne
        have h0 : w0.val i j ≠ 0 := by rwa [show (1 : (Matrix (Fin n) (Fin n) B)ˣ).val i j = 0 from Matrix.one_apply_ne fun eq => hne (congrArg e eq)] at hwne
        have := zpow_unique (B := B) (fun c => Units.ext (mul_right_cancel₀ h0 (by
          have hc := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i j) (hcomm c)
          simp only [WY.pt, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
          simpa [mul_comm] using hc.symm)))
        exact hne this)
    exact (inv_mul_eq_one.mp hw0_1).symm
  let ac0 (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) : Matrix (Fin n) (Fin n) B :=
    (z g).inv * tw0 g x * (z g).val
  have htw0_mul (g : B ≃ₐ[F] B) (x y : Matrix (Fin n) (Fin n) B) :
      tw0 g (x * y) = tw0 g x * tw0 g y := by
    simp only [htw0_eq, ga_mul_eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (d0 g).inv (d0 g).val, (d0 g).inv_val, Matrix.one_mul]
  have htw0_add (g : B ≃ₐ[F] B) (x y : Matrix (Fin n) (Fin n) B) :
      tw0 g (x + y) = tw0 g x + tw0 g y := by
    simp only [htw0_eq, mul_add, add_mul, map_add]
  have htw0_zero (g : B ≃ₐ[F] B) : tw0 g 0 = 0 := by simp only [htw0_eq, map_zero, Matrix.mul_zero, Matrix.zero_mul]
  have htw0_smul (g : B ≃ₐ[F] B) (c : B) (x : Matrix (Fin n) (Fin n) B) :
      tw0 g (c • x) = g c • tw0 g x := by
    simp only [htw0_eq, RPar.ga_smul, Matrix.mul_smul, Matrix.smul_mul]
  have htw0_one_mat (g : B ≃ₐ[F] B) : tw0 g 1 = 1 := by
    simp only [htw0_eq, ga_one_eq, Matrix.mul_one, (d0 g).val_inv]
  have htw0_coc (g k : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ G) :
      tw0 (g * k) x.val = tw0 g (tw0 k x.val) := by
    have h := hcoc_tw g k (a0 * x * a0⁻¹) (G.mul_mem (G.mul_mem ha0 hx) (G.inv_mem ha0))
    have hsimp : a0.val * (a0.inv * tw k (a0.val * x.val * a0.inv) * a0.val) * a0.inv =
        tw k (a0.val * x.val * a0.inv) := by
      simp only [Matrix.mul_assoc, a0.val_inv, Matrix.mul_one]
      rw [← Matrix.mul_assoc a0.val a0.inv, a0.val_inv, Matrix.one_mul]
    dsimp only [tw0]; rw [hsimp]; exact congrArg (fun M => a0.inv * M * a0.val) h
  have htw0_one {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ G) : tw0 1 x.val = x.val := by
    have h1 := htw0_coc 1 1 hx; rw [mul_one] at h1
    rw [htw0_eq 1 x.val, RPar.ga_one] at h1
    have h2' : (d0 1).val * x.val * (d0 1).inv =
        (d0 1).val * ((d0 1).val * x.val * (d0 1).inv) * (d0 1).inv := by
      have h3 := htw0_eq 1 ((d0 1).val * x.val * (d0 1).inv); rw [RPar.ga_one] at h3
      exact h1.trans h3
    rw [htw0_eq 1 x.val, RPar.ga_one]
    have h4 := congrArg (fun M => (d0 1).inv * M * (d0 1).val) h2'
    simp only [Matrix.mul_assoc, (d0 1).inv_val, Matrix.mul_one] at h4
    rw [← Matrix.mul_assoc (d0 1).inv (d0 1).val, (d0 1).inv_val, Matrix.one_mul,
        ← Matrix.mul_assoc (d0 1).inv (d0 1).val, (d0 1).inv_val, Matrix.one_mul] at h4
    rw [Matrix.mul_assoc]; exact h4.symm
  have hP0_iff (g : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hxG : x ∈ G) :
      x ∈ P0 ↔ ∃ y ∈ P0, y.val = (d0 g).val * RPar.ga σ g x.val * (d0 g).inv := by
    constructor
    · intro hx; obtain ⟨y, hy, hyv⟩ := hP0_stab g x hx; exact ⟨y, hy, hyv.trans (htw0_eq g x.val)⟩
    · rintro ⟨y, hyP0, hyv⟩
      obtain ⟨z', hz'P0, hz'v⟩ := hP0_stab g⁻¹ y hyP0
      have hzx : z' = x := Units.ext (by
        rw [hz'v, show a0.inv * ((d g⁻¹).val.val * RPar.ga σ g⁻¹ (a0.val * y.val * a0.inv) * (d g⁻¹).val.inv) * a0.val = tw0 g⁻¹ y.val from rfl, hyv, ← htw0_eq g x.val, ← htw0_coc g⁻¹ g hxG, inv_mul_cancel, htw0_one hxG])
      exact hzx ▸ hz'P0
  have htw0_rad (g : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ N0) :
      ∃ y ∈ N0, y.val = tw0 g x.val := by
    obtain ⟨y, hy, hyv⟩ := tw0_preserves_radSub hm hreg hr h2 huniq hno2 ht hact_G d0 hd0_G hP0_iff g hx
    exact ⟨y, hy, hyv.trans (htw0_eq g x.val).symm⟩
  have hac0_mul (g : B ≃ₐ[F] B) (x y : Matrix (Fin n) (Fin n) B) :
      ac0 g (x * y) = ac0 g x * ac0 g y := by
    simp only [ac0, htw0_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (z g).val (z g).inv, (z g).val_inv, Matrix.one_mul]
  have hac0_one (g : B ≃ₐ[F] B) : ac0 g 1 = 1 := by
    simp only [ac0, htw0_one_mat, Matrix.mul_one, (z g).inv_val]
  have hac0_zero (g : B ≃ₐ[F] B) : ac0 g 0 = 0 := by
    simp only [ac0, htw0_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hac0_add (g : B ≃ₐ[F] B) (x y : Matrix (Fin n) (Fin n) B) :
      ac0 g (x + y) = ac0 g x + ac0 g y := by
    simp only [ac0, htw0_add, mul_add, add_mul]
  have hac0_smul (g : B ≃ₐ[F] B) (c : B) (x : Matrix (Fin n) (Fin n) B) :
      ac0 g (c • x) = g c • ac0 g x := by
    simp only [ac0, htw0_smul, Matrix.mul_smul, Matrix.smul_mul]
  have hac0_T (g : B ≃ₐ[F] B) (c : Bˣ) :
      ac0 g (WY.pt e c) = WY.pt e (Units.map g.toRingHom.toMonoidHom c) := by
    simp only [ac0, hz_eq g c, Matrix.mul_assoc]
    rw [(z g).inv_val, Matrix.mul_one, ← Matrix.mul_assoc, (z g).inv_val, Matrix.one_mul]
  have hac0_weight (g : B ≃ₐ[F] B) (i j p' q : Fin n)
      (hne : ac0 g (Matrix.single i j 1) p' q ≠ 0) : e p' - e q = e i - e j := by
    apply zpow_unique (B := B); intro c
    let c' := Units.map g⁻¹.toRingHom.toMonoidHom c
    have hgc : Units.map g.toRingHom.toMonoidHom c' = c := Units.ext (by simp [c'])
    have h1 : WY.pt e c' * Matrix.single i j (1 : B) * (WY.pt e c')⁻¹ =
        ((c' ^ (e i - e j) : Bˣ) : B) • Matrix.single i j 1 := by
      rw [show (WY.pt e c')⁻¹ = WY.pt e c'⁻¹ by
        rw [Matrix.inv_eq_right_inv]; ext a b'
        simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs
        · rw [inv_zpow_u c', ← Units.val_mul, mul_inv_cancel, Units.val_one]
        · rfl]
      ext a b'; simp only [WY.pt, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hab : i = a ∧ j = b'
      · obtain ⟨rfl, rfl⟩ := hab; simp only [and_self, ↓reduceIte, mul_one, zpow_sub c', ← inv_zpow_u c', Units.val_mul]
      · simp only [hab, ↓reduceIte, mul_zero, zero_mul]
    have h2' := congrArg (ac0 g) h1
    rw [hac0_mul, hac0_mul, hac0_T, hac0_smul, hgc] at h2'
    have hTinv : ac0 g (WY.pt e c')⁻¹ = (WY.pt e c)⁻¹ := by
      symm; apply Matrix.inv_eq_right_inv
      rw [← hgc, ← hac0_T g c', ← hac0_mul]
      have : WY.pt e c' * (WY.pt e c')⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by
        rw [WY.pt, Matrix.det_diagonal]
        exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun k _ => (c' ^ e k).isUnit)
      rw [this, hac0_one]
    rw [hTinv] at h2'
    have hpq := congrArg (fun M : Matrix (Fin n) (Fin n) B => M p' q) h2'
    rw [show (WY.pt e c)⁻¹ = WY.pt e c⁻¹ by
      rw [Matrix.inv_eq_right_inv]; ext a b'
      simp only [WY.pt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · rw [inv_zpow_u c, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      · rfl] at hpq
    simp only [WY.pt, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hpq
    have hval : ((c ^ e p' : Bˣ) : B) * ((c⁻¹ ^ e q : Bˣ) : B) = ((c ^ (e i - e j) : Bˣ) : B) :=
      mul_right_cancel₀ hne (by
        have hgpow : g ((c' ^ (e i - e j) : Bˣ) : B) = ((c ^ (e i - e j) : Bˣ) : B) := by
          rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]; congr 1; simp [c']
        rw [hgpow] at hpq
        calc ((c ^ e p' : Bˣ) : B) * ((c⁻¹ ^ e q : Bˣ) : B) * ac0 g (Matrix.single i j 1) p' q
          = ((c ^ e p' : Bˣ) : B) * ac0 g (Matrix.single i j 1) p' q * ((c⁻¹ ^ e q : Bˣ) : B) := by ring
          _ = ((c ^ (e i - e j) : Bˣ) : B) * ac0 g (Matrix.single i j 1) p' q := hpq)
    exact Units.ext (by
      rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ (Units.ne_zero c), div_eq_mul_inv,
        ← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val,
        ← Units.val_inv_eq_inv_val, ← inv_zpow_u c]
      exact hval)
  have hac0_sum {ι : Type} (g : B ≃ₐ[F] B) (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) B) :
      ac0 g (∑ i ∈ s, f i) = ∑ i ∈ s, ac0 g (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [hac0_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hac0_add, ih]
  have hac0_lin (g : B ≃ₐ[F] B) (M : Matrix (Fin n) (Fin n) B) :
      ac0 g M = ∑ i : Fin n, ∑ j : Fin n, g (M i j) • ac0 g (Matrix.single i j 1) := by
    have hdecomp : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : B) := by
      ext p' q; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        ite_and, mul_ite, mul_one, mul_zero]; simp
    conv_lhs => rw [hdecomp]
    simp_rw [hac0_sum, hac0_smul]
  have hac0_layer (g : B ≃ₐ[F] B) (m : ℤ) (x : Matrix (Fin n) (Fin n) B) :
      ac0 g (RPar.layer e m x) = RPar.layer e m (ac0 g x) := by
    ext p' q
    rw [hac0_lin g (RPar.layer e m x), hac0_lin g x]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RPar.layer, Matrix.of_apply]
    split_ifs with hpq
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hne : ac0 g (Matrix.single i j 1) p' q = 0
      · simp [hne]
      · simp [(hac0_weight g i j p' q hne).symm.trans hpq]
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hne : ac0 g (Matrix.single i j 1) p' q = 0
      · simp [hne]
      · simp [show e i - e j ≠ m from fun h' => hpq ((hac0_weight g i j p' q hne).trans h')]
  have hac0_deep (g : B ≃ₐ[F] B) (m : ℤ) {x : Matrix (Fin n) (Fin n) B} (hx : RPar.deep e m x) :
      RPar.deep e m (ac0 g x) := by
    intro p' q hpq
    have hsub : ac0 g x - 1 = ac0 g (x - 1) := by
      have hneg (M : Matrix (Fin n) (Fin n) B) : ac0 g (-M) = -ac0 g M := by
        rw [show -M = (-1 : B) • M by simp, hac0_smul, map_neg, map_one, neg_one_smul]
      rw [sub_eq_add_neg, sub_eq_add_neg, hac0_add, hneg, hac0_one]
    rw [hsub, hac0_lin g (x - 1)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hne : ac0 g (Matrix.single i j 1) p' q = 0
    · simp [hne]
    · rw [hx i j ((hac0_weight g i j p' q hne) ▸ hpq), map_zero, zero_mul]
  have hz_law (g k : B ≃ₐ[F] B) : (z (g * k)).val = (z g).val * ac0 g (z k).val := by
    obtain ⟨y, hyN, hyv⟩ := htw0_rad g (hzN k)
    have hmul_eq : y * z g = z (g * k) := by
      apply hz_uniq (g * k) (N0.mul_mem hyN (hzN g))
      intro c
      have hkc : Units.map (g * k).toRingHom.toMonoidHom c =
          Units.map g.toRingHom.toMonoidHom (Units.map k.toRingHom.toMonoidHom c) :=
        Units.ext rfl
      obtain ⟨ptc, hptcG, hptcv⟩ := hm.co b c
      rw [← hptcv, htw0_coc g k hptcG, hptcv, hz_eq k c, htw0_mul, htw0_mul, hz_eq g, ← hyv, hkc]
      have hyinv : y.inv = tw0 g (z k).inv := by
        have hm1 : y.val * tw0 g (z k).inv = 1 := by rw [hyv, ← htw0_mul, (z k).val_inv, htw0_one_mat]
        calc y.inv = y.inv * (y.val * tw0 g (z k).inv) := by rw [hm1, Matrix.mul_one]
          _ = tw0 g (z k).inv := by rw [← Matrix.mul_assoc, y.inv_val, Matrix.one_mul]
      rw [← hyinv]
      have hinv_p : (y * z g).inv = (z g).inv * y.inv :=
        congrArg Units.val (show (y * z g)⁻¹ = (z g)⁻¹ * y⁻¹ by group)
      change _ = (y.val * (z g).val) * _ * (y * z g).inv
      rw [hinv_p]; simp only [Matrix.mul_assoc]
    have hval := congrArg Units.val hmul_eq.symm
    change (z (g * k)).val = y.val * (z g).val at hval
    rw [hval, hyv]; simp only [ac0, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (z g).val (z g).inv, (z g).val_inv, Matrix.one_mul]
  have hac0_coc (g k : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ G) :
      ac0 (g * k) x.val = ac0 g (ac0 k x.val) := by
    have hzinv : (z (g * k)).inv = ac0 g (z k).inv * (z g).inv := by
      have hm1 : (z (g * k)).val * (ac0 g (z k).inv * (z g).inv) = 1 := by
        rw [hz_law g k]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (ac0 g (z k).val), ← hac0_mul, (z k).val_inv, hac0_one, Matrix.one_mul,
          (z g).val_inv]
      calc (z (g * k)).inv = (z (g * k)).inv * ((z (g * k)).val * (ac0 g (z k).inv * (z g).inv)) := by
            rw [hm1, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, (z (g * k)).inv_val, Matrix.one_mul]
    have h1 : ac0 g (ac0 k x.val) = ac0 g (z k).inv * ac0 g (tw0 k x.val) * ac0 g (z k).val := by
      simp only [ac0, hac0_mul]
    rw [h1]; simp only [ac0, hzinv, htw0_coc g k hx, hz_law g k, Matrix.mul_assoc]
  let hac0_unit (g : B ≃ₐ[F] B) (x : (Matrix (Fin n) (Fin n) B)ˣ) :
      (Matrix (Fin n) (Fin n) B)ˣ :=
    ⟨ac0 g x.val, ac0 g x.inv,
      by rw [← hac0_mul, x.val_inv, hac0_one],
      by rw [← hac0_mul, x.inv_val, hac0_one]⟩
  have hac0_N0 (g : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hx : x ∈ N0) :
      hac0_unit g x ∈ N0 := by
    obtain ⟨y, hyN, hyv⟩ := htw0_rad g hx
    have heq : hac0_unit g x = (z g)⁻¹ * y * z g := Units.ext (by
      rw [show (hac0_unit g x).val = ac0 g x.val from rfl,
        show ((z g)⁻¹ * y * z g).val = (z g).inv * y.val * (z g).val from rfl,
        show ac0 g x.val = (z g).inv * tw0 g x.val * (z g).val from rfl, ← hyv])
    exact heq ▸ N0.mul_mem (N0.mul_mem (N0.inv_mem (hzN g)) hyN) (hzN g)
  have hz_near : ∀ᶠ g : B ≃ₐ[F] B in nhds 1, z g = 1 := by
    have h1 : ∀ᶠ g in nhds 1, g ∈ α.ker := hα_ker.mem_nhds α.ker.one_mem
    have h2' : ∀ᶠ g in nhds 1, d g = d 1 :=
      (hloc.isOpen_fiber (d 1)).mem_nhds rfl
    have h3 : ∀ i j : Fin n, ∀ᶠ g : B ≃ₐ[F] B in nhds 1, g (a0.val i j) = a0.val i j := fun i j =>
      (stabilizer_isOpen_of_isIntegral (K := F) (a0.val i j)).mem_nhds (Subgroup.one_mem _)
    filter_upwards [h1, h2', eventually_all.mpr fun i => eventually_all.mpr (h3 i)] with g hg1 hg2 hg3
    have hgσ : σ g = 1 := (hσ_α g).mpr hg1
    have hga0 : RPar.ga σ g a0.val = a0.val := by
      ext i j; rw [RPar.ga_apply, show σ g⁻¹ = 1 by rw [map_inv, hgσ, inv_one]]; exact hg3 i j
    have hga0i : RPar.ga σ g a0.inv = a0.inv := by
      have hm1 : a0.val * RPar.ga σ g a0.inv = 1 := by rw [← hga0, ← ga_mul_eq, a0.val_inv, ga_one_eq]
      calc RPar.ga σ g a0.inv = a0.inv * (a0.val * RPar.ga σ g a0.inv) := by rw [← Matrix.mul_assoc, a0.inv_val, Matrix.one_mul]
        _ = a0.inv := by rw [hm1, Matrix.mul_one]
    symm
    apply hz_uniq g N0.one_mem; intro c
    let gc := Units.map g.toRingHom.toMonoidHom c
    have hga_pt : RPar.ga σ g (WY.pt e c) = WY.pt e gc := by
      ext i j; simp only [RPar.ga_apply, show σ g⁻¹ = 1 by rw [map_inv, hgσ, inv_one],
        Equiv.Perm.one_apply, WY.pt, Matrix.diagonal_apply]
      split_ifs
      · rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl
      · exact map_zero g
    have hstep : tw0 g (WY.pt e c) = tw0 1 (WY.pt e gc) := by
      change a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * WY.pt e c * a0.inv) * (d g).val.inv) * a0.val =
        a0.inv * ((d 1).val.val * RPar.ga σ 1 (a0.val * WY.pt e gc * a0.inv) * (d 1).val.inv) * a0.val
      rw [hg2, ga_mul_eq, ga_mul_eq, hga0, hga0i, hga_pt, RPar.ga_one]
    rw [hstep]
    obtain ⟨ptg, hptgG, hptgv⟩ := hm.co b gc
    rw [← hptgv, htw0_one hptgG, hptgv]; simp
  have hz_sep (g : B ≃ₐ[F] B) : RPar.sep F (z g).val := by
    by_contra hns
    have hns' : ∃ x ∈ Finset.univ.image (fun ij : Fin n × Fin n => (z g).val ij.1 ij.2),
        ¬ IsSeparable F x := by
      unfold RPar.sep at hns; push Not at hns
      obtain ⟨i, j, hij⟩ := hns
      exact ⟨(z g).val i j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩,
        fun hs => hij (mem_separableClosure_iff.mpr hs)⟩
    obtain ⟨K, D, hFsK, hmemK, hDs, hDmul, x0, hx0s, hx0K, hDx0⟩ :=
      exists_nonzero_sep_deriv p _ hns'
    have hD1 : D 1 = 0 := hDs 1 (mem_separableClosure_iff.mp (one_mem _))
    obtain ⟨uK, huK_eq⟩ := mat_unit_lift (K := K) (u := z g) fun i j =>
      hmemK _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    let Du : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D (uK.val i j)
    let Xmat : Matrix (Fin n) (Fin n) K := uK.inv * Du
    have hX0 : Xmat = 0 := by
      ext i j
      by_cases hle : e i ≤ e j
      · have hDu_lo : ∀ a c : Fin n, e a ≤ e c → Du a c = 0 := fun a c hac => by
          apply hDs
          have hval : (uK.val a c).val = (1 : Matrix (Fin n) (Fin n) B) a c :=
            (congrArg (fun M : Matrix (Fin n) (Fin n) B => M a c) (congrArg Units.val huK_eq)).trans
              ((hzN g).2 a c hac)
          rw [hval, Matrix.one_apply]; split_ifs <;> [exact mem_separableClosure_iff.mp (one_mem _); exact mem_separableClosure_iff.mp (zero_mem _)]
        have : (∑ k : Fin n, uK.inv i k * Du k j) = (0 : Matrix (Fin n) (Fin n) K) i j := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases h1 : e k ≤ e j
          · rw [hDu_lo k j h1, mul_zero]
          · have hik : e i ≤ e k := by omega
            have huk : uK.inv i k = (1 : Matrix (Fin n) (Fin n) K) i k := by
              apply K.val.injective
              have hv : (uK.inv i k).val = (z g).inv i k :=
                congrArg (fun M : Matrix (Fin n) (Fin n) B => M i k) (congrArg Units.inv huK_eq)
              change (uK.inv i k).val = ((1 : Matrix (Fin n) (Fin n) K) i k).val
              rw [hv, show (z g).inv = (z g)⁻¹.val from rfl, (N0.inv_mem (hzN g)).2 i k hik,
                Matrix.one_apply, Matrix.one_apply]
              split_ifs <;> simp
            rw [huk, Matrix.one_apply]
            split_ifs with he
            · subst he; exact absurd hle h1
            · exact zero_mul _
        exact congrArg Subtype.val this
      · have hpow_ne : ∃ t : Fˣ, (algebraMap F B t.val) ^ (e i - e j).toNat ≠ 1 := by
          let P : Polynomial F := Polynomial.X ^ (e i - e j).toNat - Polynomial.C 1
          have hP0 : P ≠ 0 := by
            intro h'; have hd := congrArg Polynomial.natDegree h'
            have hdegP : P.natDegree = (e i - e j).toNat :=
              Polynomial.natDegree_X_pow_sub_C (n := (e i - e j).toNat) (1 : F)
            rw [hdegP, Polynomial.natDegree_zero] at hd; omega
          obtain ⟨u, hu0, huP⟩ : ∃ u : F, u ≠ 0 ∧ P.eval u ≠ 0 := by
            by_contra! hall
            exact hP0 (P.eq_zero_of_infinite_isRoot ((Set.infinite_univ.sdiff
              (Set.finite_singleton 0)).mono fun u (hu : u ∈ Set.univ \ {0}) => hall u hu.2))
          refine ⟨Units.mk0 u hu0, fun he => huP ((algebraMap F B).injective (by
            simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_one, map_sub, map_pow, map_one, Units.val_mk0] at he ⊢
            rw [he, sub_self, map_zero]))⟩
        obtain ⟨t, htne⟩ := hpow_ne
        let tB : Bˣ := Units.map (algebraMap F B).toMonoidHom t
        have hgtB : Units.map g.toRingHom.toMonoidHom tB = tB := Units.ext (g.commutes t.val)
        have hpt_sep : RPar.sep F (WY.pt e tB) :=
          diag_sep (t := tB) ((separableClosure F B).algebraMap_mem t.val) e
        have hconj_sep : RPar.sep F ((z g).val * WY.pt e tB * (z g).inv) := by
          rw [← hgtB, ← hz_eq g tB]
          obtain ⟨ptG, hptGG, hptGv⟩ := hm.co b tB
          have ha0i_sep : RPar.sep F a0.inv := by rw [← TcV.un_inv a0]; exact ha0_sep.inv a0.isUnit
          have ha_pt : RPar.sep F (a0 * ptG * a0⁻¹).val :=
            (ha0_sep.mul (hptGv ▸ hpt_sep)).mul ha0i_sep
          have htw_sep := hsep_tw g (a0 * ptG * a0⁻¹)
            (G.mul_mem (G.mul_mem ha0 hptGG) (G.inv_mem ha0)) ha_pt
          change RPar.sep F (a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * WY.pt e tB * a0.inv) * (d g).val.inv) * a0.val)
          rw [← hptGv]
          exact (ha0i_sep.mul htw_sep).mul ha0_sep
        have hptK_mem : ∀ a c : Fin n, WY.pt e tB a c ∈ K := fun a c => hFsK (hpt_sep a c)
        let ptK : Matrix (Fin n) (Fin n) K := Matrix.of fun a c => ⟨WY.pt e tB a c, hptK_mem a c⟩
        have hDpt : (Matrix.of fun a c => D (ptK a c)) = 0 := by
          ext a c
          have hsep_ac : IsSeparable F (ptK a c).val := mem_separableClosure_iff.mp (hpt_sep a c)
          exact congrArg Subtype.val (hDs (ptK a c) hsep_ac)
        have hDconj : (Matrix.of fun a c => D ((uK.val * ptK * uK.inv) a c)) = 0 := by
          ext a c
          have hval : ((uK.val * ptK * uK.inv) a c).val = ((z g).val * WY.pt e tB * (z g).inv) a c := by
            have := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a c)
              (show (Units.map K.val.mapMatrix.toMonoidHom uK).val * WY.pt e tB *
                (Units.map K.val.mapMatrix.toMonoidHom uK).inv = (z g).val * WY.pt e tB * (z g).inv by
                rw [huK_eq])
            rw [← this]; simp [Matrix.mul_apply, ptK]
          have hsep_ac : IsSeparable F ((uK.val * ptK * uK.inv) a c).val :=
            hval ▸ mem_separableClosure_iff.mp (hconj_sep a c)
          exact congrArg Subtype.val (hDs ((uK.val * ptK * uK.inv) a c) hsep_ac)
        rw [mat_deriv_mul D hDmul (uK.val * ptK) uK.inv,
            mat_deriv_mul D hDmul uK.val ptK, hDpt, mat_deriv_inv D hDmul hD1 uK] at hDconj
        simp only [Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul, Xmat, Du] at hDconj
        have hcomm : Xmat * ptK - ptK * Xmat = 0 := by
          have := congrArg (fun M => uK.inv * M * uK.val) hDconj
          simp only [Matrix.mul_zero, Matrix.zero_mul, mul_add, add_mul, Matrix.mul_neg,
            Matrix.neg_mul, Matrix.mul_assoc, uK.inv_val, Matrix.mul_one] at this
          rw [← Matrix.mul_assoc uK.inv Du ptK, ← Matrix.mul_assoc uK.inv uK.val, uK.inv_val,
            Matrix.one_mul, ← sub_eq_add_neg] at this
          exact this
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) K => (M i j).val) hcomm
        have hij' : (∑ k, (Xmat i k).val * (ptK k j).val) - (∑ k, (ptK i k).val * (Xmat k j).val) = 0 := by
          change K.val ((Xmat * ptK - ptK * Xmat) i j) = K.val 0 at hij
          have hv : ∀ z : K, K.val z = z.val := fun _ => rfl
          rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
            map_sub, map_sum, map_sum, map_zero] at hij
          simp only [map_mul, hv] at hij
          exact hij
        simp only [ptK, Matrix.of_apply, WY.pt, Matrix.diagonal_apply] at hij'
        have hdiff_ne : (tB ^ e j : Bˣ).val - (tB ^ e i : Bˣ).val ≠ 0 := by
          intro h0; apply htne
          have h1 : (tB ^ (e i - e j) : Bˣ).val = 1 := by
            have heq : (tB ^ e i : Bˣ) = tB ^ e j := Units.ext (sub_eq_zero.mp h0).symm
            rw [zpow_sub tB, heq, mul_inv_cancel, Units.val_one]
          rw [← Int.toNat_of_nonneg (by omega : 0 ≤ e i - e j), zpow_natCast,
            Units.val_pow_eq_pow_val] at h1
          exact h1
        have heq_d : (Xmat i j).val * ((tB ^ e j : Bˣ).val - (tB ^ e i : Bˣ).val) = 0 := by
          rw [← hij']; simp [Finset.sum_ite_eq', Finset.sum_ite_eq]; ring
        exact (mul_eq_zero.mp heq_d).resolve_right hdiff_ne
    have hDu0 : Du = 0 := by
      have : uK.val * Xmat = Du := by simp only [Xmat, ← Matrix.mul_assoc, uK.val_inv, Matrix.one_mul]
      rw [← this, hX0, Matrix.mul_zero]
    obtain ⟨ij, _, hx0_eq⟩ := Finset.mem_image.mp hx0s
    apply hDx0
    have := congrArg (fun M : Matrix (Fin n) (Fin n) K => M ij.1 ij.2) hDu0
    have hval := congrArg (fun M : Matrix (Fin n) (Fin n) B => M ij.1 ij.2) (congrArg Units.val huK_eq)
    have heq : (⟨x0, hx0K⟩ : K) = uK.val ij.1 ij.2 := Subtype.ext (hx0_eq.symm.trans hval.symm)
    rw [heq]; exact this
  have hac0_sep (g : B ≃ₐ[F] B) {x : (Matrix (Fin n) (Fin n) B)ˣ} (hxG : x ∈ G) (hx : RPar.sep F x.val) :
      RPar.sep F (ac0 g x.val) := by
    have ha_x : RPar.sep F (a0.val * x.val * a0.inv) :=
      (ha0_sep.mul hx).mul (by rw [← TcV.un_inv a0]; exact ha0_sep.inv a0.isUnit)
    have htw_s := hsep_tw g (a0 * x * a0⁻¹) (G.mul_mem (G.mul_mem ha0 hxG) (G.inv_mem ha0)) ha_x
    have ha0i_sep : RPar.sep F a0.inv := by rw [← TcV.un_inv a0]; exact ha0_sep.inv a0.isUnit
    have hzi_sep : RPar.sep F (z g).inv := by rw [← TcV.un_inv (z g)]; exact (hz_sep g).inv (z g).isUnit
    have htw0_s : RPar.sep F (tw0 g x.val) := (ha0i_sep.mul htw_s).mul ha0_sep
    exact (hzi_sep.mul htw0_s).mul (hz_sep g)
  obtain ⟨M, hM⟩ := RPar.depth_bound e
  have hstep (m : ℤ) (hm_pos : 0 < m) (z' : (B ≃ₐ[F] B) → (Matrix (Fin n) (Fin n) B)ˣ)
      (hz'N : ∀ g, z' g ∈ N0)
      (hz'_law : ∀ g k, (z' (g * k)).val = (z' g).val * ac0 g (z' k).val)
      (hz'_near : ∀ᶠ g in nhds 1, z' g = 1)
      (hz'_sep : ∀ g, RPar.sep F (z' g).val)
      (hz'_deep : ∀ g, RPar.deep e m (z' g).val) :
      ∃ y ∈ N0, RPar.sep F y.val ∧
        let z'' := fun g => y⁻¹ * z' g * hac0_unit g y
        (∀ g, z'' g ∈ N0) ∧
        (∀ g k, (z'' (g * k)).val = (z'' g).val * ac0 g (z'' k).val) ∧
        (∀ᶠ g in nhds 1, z'' g = 1) ∧
        (∀ g, RPar.sep F (z'' g).val) ∧
        (∀ g, RPar.deep e (m + 1) (z'' g).val) := by
    obtain ⟨E, hEfd, hEfix⟩ := (krullTopology_mem_nhds_one_iff F B _).mp hz'_near
    letI : Fintype (RPar.Hom E) := Fintype.ofFinite _
    obtain ⟨c, sc, mapc, hw⟩ := weights_sep p E hm_pos
    let Y (a : RPar.Hom E) := RPar.layer e m (z' (RPar.rep E a)).val
    let Bmat := ∑ a : RPar.Hom E, c a • Y a
    have hlift (a : RPar.Hom E) : ∃ y ∈ N0, RPar.sep F y.val ∧ RPar.deep e m y.val ∧
        RPar.layer e m y.val = c a • Y a := by
      obtain ⟨t, st, et⟩ := hw a
      obtain ⟨bt, hbtG, hbtv⟩ := hm.co b t
      have hbt_sep : RPar.sep F bt.val := by rw [hbtv]; exact diag_sep st e
      have hbti_sep : RPar.sep F (bt⁻¹).val := by
        rw [show (bt⁻¹).val = bt.val⁻¹ from (TcV.un_inv bt).symm]; exact hbt_sep.inv bt.isUnit
      refine ⟨bt * z' (RPar.rep E a) * bt⁻¹, ?_,
        (hbt_sep.mul (hz'_sep _)).mul hbti_sep, ?_⟩
      · exact (radSub_normal_parabSub e).2 bt ⟨hbtG, fun i j hij => by
          rw [hbtv, WY.pt, Matrix.diagonal_apply_ne _ fun eq => hij.ne (congrArg e eq)]⟩ _ (hz'N _)
      · have hconj : (bt * z' (RPar.rep E a) * bt⁻¹).val =
            WC.ad (WY.pt e t) (z' (RPar.rep E a)).val := by
          change bt.val * (z' (RPar.rep E a)).val * bt.inv = _
          rw [show bt.inv = bt.val⁻¹ from (TcV.un_inv bt).symm, hbtv]; rfl
        rw [hconj, ← et]
        exact (hz'_deep _).scale t
    obtain ⟨y, hyN, hys, hyd, hye⟩ := lift_sum_rad hm_pos Finset.univ _ (fun a _ => hlift a)
    refine ⟨y, hyN, hys, ?_, ?_, ?_, ?_, ?_⟩
    · intro g
      exact N0.mul_mem (N0.mul_mem (N0.inv_mem hyN) (hz'N g)) (hac0_N0 g hyN)
    · intro g k
      have hcy : (hac0_unit (g * k) y).val = ac0 g (ac0 k y.val) :=
        hac0_coc g k (radSub_le_parabSub e hyN).1
      have hmul : (y⁻¹ * z' (g * k) * hac0_unit (g * k) y).val =
          y.inv * (z' (g * k)).val * ac0 (g * k) y.val := rfl
      rw [hmul, hz'_law g k, hac0_coc g k (radSub_le_parabSub e hyN).1]
      change _ = (y.inv * (z' g).val * ac0 g y.val) * ac0 g (y.inv * (z' k).val * ac0 k y.val)
      have hyinv : ac0 g y.val * ac0 g y.inv = 1 := by rw [← hac0_mul, y.val_inv, hac0_one]
      calc y.inv * ((z' g).val * ac0 g (z' k).val) * ac0 g (ac0 k y.val)
        = y.inv * (z' g).val * (ac0 g (z' k).val * ac0 g (ac0 k y.val)) := by simp only [Matrix.mul_assoc]
        _ = y.inv * (z' g).val * ((ac0 g y.val * ac0 g y.inv) * (ac0 g (z' k).val * ac0 g (ac0 k y.val))) := by rw [hyinv, Matrix.one_mul]
        _ = (y.inv * (z' g).val * ac0 g y.val) * (ac0 g y.inv * ac0 g (z' k).val * ac0 g (ac0 k y.val)) := by simp only [Matrix.mul_assoc]
        _ = (y.inv * (z' g).val * ac0 g y.val) * ac0 g (y.inv * (z' k).val * ac0 k y.val) := by rw [hac0_mul g (y.inv * (z' k).val), hac0_mul g y.inv]
    · have h1 : ∀ᶠ g in nhds 1, g ∈ α.ker := hα_ker.mem_nhds α.ker.one_mem
      have h2' : ∀ᶠ g in nhds 1, d g = d 1 :=
        (hloc.isOpen_fiber (d 1)).mem_nhds rfl
      have h3 : ∀ i j : Fin n, ∀ᶠ g : B ≃ₐ[F] B in nhds 1, g (a0.val i j) = a0.val i j := fun i j =>
        (stabilizer_isOpen_of_isIntegral (K := F) (a0.val i j)).mem_nhds (Subgroup.one_mem _)
      have h4 : ∀ i j : Fin n, ∀ᶠ g : B ≃ₐ[F] B in nhds 1, g (y.val i j) = y.val i j := fun i j =>
        (stabilizer_isOpen_of_isIntegral (K := F) (y.val i j)).mem_nhds (Subgroup.one_mem _)
      filter_upwards [hz'_near, hz_near, h1, h2',
        eventually_all.mpr fun i => eventually_all.mpr (h3 i),
        eventually_all.mpr fun i => eventually_all.mpr (h4 i)] with g hg' hg1 hgα hgd hga0 hgy
      have hgσ : σ g = 1 := (hσ_α g).mpr hgα
      have hga0_m : RPar.ga σ g a0.val = a0.val := by
        ext i j; rw [RPar.ga_apply, show σ g⁻¹ = 1 by rw [map_inv, hgσ, inv_one]]; exact hga0 i j
      have hga0i_m : RPar.ga σ g a0.inv = a0.inv := by
        have hm1 : a0.val * RPar.ga σ g a0.inv = 1 := by rw [← hga0_m, ← ga_mul_eq, a0.val_inv, ga_one_eq]
        calc RPar.ga σ g a0.inv = a0.inv * (a0.val * RPar.ga σ g a0.inv) := by rw [← Matrix.mul_assoc, a0.inv_val, Matrix.one_mul]
          _ = a0.inv := by rw [hm1, Matrix.mul_one]
      have hgy_m : RPar.ga σ g y.val = y.val := by
        ext i j; rw [RPar.ga_apply, show σ g⁻¹ = 1 by rw [map_inv, hgσ, inv_one]]; exact hgy i j
      have hac0_y : hac0_unit g y = y := Units.ext (by
        change (z g).inv * (a0.inv * ((d g).val.val * RPar.ga σ g (a0.val * y.val * a0.inv) *
          (d g).val.inv) * a0.val) * (z g).val = y.val
        rw [hg1, hgd, ga_mul_eq, ga_mul_eq, hga0_m, hga0i_m, hgy_m]
        have := htw0_one (radSub_le_parabSub e hyN).1
        simpa [tw0, tw, RPar.ga_one] using this)
      rw [hg', hac0_y, mul_one, inv_mul_cancel]
    · intro g
      have h1 : RPar.sep F y.inv := by rw [← TcV.un_inv y]; exact hys.inv y.isUnit
      exact (h1.mul (hz'_sep g)).mul (hac0_sep g (radSub_le_parabSub e hyN).1 hys)
    · intro g
      have hB_eq : ac0 g Bmat + RPar.layer e m (z' g).val = Bmat := by
        unfold Bmat; rw [hac0_sum]
        have sc' : ∑ a : RPar.Hom E, g (c a) = 1 := by rw [← map_sum, sc, map_one]
        conv_lhs => rhs; rw [← one_smul B (RPar.layer e m (z' g).val), ← sc', Finset.sum_smul]
        rw [← Finset.sum_add_distrib]
        apply Fintype.sum_equiv (RPar.relab E g)
        intro a
        rw [hac0_smul, ← smul_add, mapc, add_comm]
        unfold Y
        have ef : z' (g * RPar.rep E a) = z' (RPar.rep E (RPar.relab E g a)) := by
          let b' := RPar.rep E (RPar.relab E g a)
          have hfix_rel : b'⁻¹ * (g * RPar.rep E a) ∈ E.fixingSubgroup := by
            apply (E.mem_fixingSubgroup_iff _).mpr; intro t ht'
            have eq : b' t = g (RPar.rep E a t) := by
              change RPar.rep E (RPar.relab E g a) (⟨t, ht'⟩ : E).val = g (RPar.rep E a (⟨t, ht'⟩ : E).val)
              rw [RPar.rep_val, RPar.rep_val]; rfl
            rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← eq]; exact b'.symm_apply_apply _
          have e' := hz'_law b' (b'⁻¹ * (g * RPar.rep E a))
          rw [mul_inv_cancel_left, show z' (b'⁻¹ * (g * RPar.rep E a)) = 1 from
            hEfix hfix_rel, Units.val_one, hac0_one, Matrix.mul_one] at e'
          exact Units.ext e'
        rw [← ef, hz'_law, hac0_layer,
          ((hz'_deep g).prod (hac0_deep g m (hz'_deep (RPar.rep E a))) hm_pos).2]
      change RPar.deep e (m + 1) (y.inv * (z' g).val * ac0 g y.val)
      obtain ⟨d1, h1⟩ := (hyd.inv hm_pos).prod (hz'_deep g) hm_pos
      obtain ⟨d2, h2'⟩ := d1.prod (hac0_deep g m hyd) hm_pos
      have hyinv : y.inv = y.val⁻¹ := (TcV.un_inv y).symm
      rw [hyinv] at *
      apply d2.zero hm_pos
      rw [h2', h1, hyd.lyInv hm_pos, ← hac0_layer, hye]
      change -Bmat + RPar.layer e m (z' g).val + ac0 g Bmat = 0
      rw [add_assoc, add_comm _ (ac0 g Bmat), hB_eq, neg_add_cancel]
  have hind (k : ℕ) :
      ∃ v ∈ N0, RPar.sep F v.val ∧
        let z' := fun g => v⁻¹ * z g * hac0_unit g v
        (∀ g, z' g ∈ N0) ∧
        (∀ g k', (z' (g * k')).val = (z' g).val * ac0 g (z' k').val) ∧
        (∀ᶠ g in nhds 1, z' g = 1) ∧
        (∀ g, RPar.sep F (z' g).val) ∧
        (∀ g, RPar.deep e (1 + (k : ℤ)) (z' g).val) := by
    induction k with
    | zero =>
      refine ⟨1, N0.one_mem, by
        intro i j; change (1 : Matrix (Fin n) (Fin n) B) i j ∈ separableClosure F B
        rw [Matrix.one_apply]; split_ifs <;> [exact one_mem _; exact zero_mem _], ?_⟩
      have heq : (fun g => (1 : (Matrix (Fin n) (Fin n) B)ˣ)⁻¹ * z g * hac0_unit g 1) = z := by
        funext g; exact Units.ext (by change (1 : Matrix (Fin n) (Fin n) B) * (z g).val * ac0 g 1 = (z g).val; rw [hac0_one, one_mul, mul_one])
      rw [heq]
      refine ⟨hzN, hz_law, hz_near, hz_sep, fun g => by
        rw [Nat.cast_zero, add_zero]
        intro i j hij; rw [Matrix.sub_apply, (hzN g).2 i j (by omega), sub_self]⟩
    | succ k ih =>
      obtain ⟨v, hvN, hvs, hz'N, hz'_law, hz'_near, hz'_sep, hz'_deep⟩ := ih
      obtain ⟨y, hyN, hys, hz''N, hz''_law, hz''_near, hz''_sep, hz''_deep⟩ :=
        hstep (1 + (k : ℤ)) (by omega) (fun g => v⁻¹ * z g * hac0_unit g v)
          hz'N hz'_law hz'_near hz'_sep hz'_deep
      refine ⟨v * y, N0.mul_mem hvN hyN, hvs.mul hys, ?_⟩
      have hcomb : (fun g => (v * y)⁻¹ * z g * hac0_unit g (v * y)) =
          (fun g => y⁻¹ * (v⁻¹ * z g * hac0_unit g v) * hac0_unit g y) := by
        funext g; apply Units.ext
        have h1 : ((v * y)⁻¹ * z g * hac0_unit g (v * y)).val =
            y.inv * v.inv * (z g).val * ac0 g (v.val * y.val) := by
          change ((v * y)⁻¹).val * (z g).val * ac0 g (v.val * y.val) = _
          rw [show ((v * y)⁻¹).val = y.inv * v.inv from
            congrArg Units.val (show (v * y)⁻¹ = y⁻¹ * v⁻¹ by group)]
        rw [h1, hac0_mul]; change _ = y.inv * (v.inv * (z g).val * ac0 g v.val) * ac0 g y.val
        simp only [Matrix.mul_assoc]
      rw [hcomb, show 1 + ((k + 1 : ℕ) : ℤ) = (1 + (k : ℤ)) + 1 by push_cast; ring]
      exact ⟨hz''N, hz''_law, hz''_near, hz''_sep, hz''_deep⟩
  obtain ⟨v, hvN, hvs, _, _, _, _, hdeep⟩ := hind M.toNat
  have hv_fix (g : B ≃ₐ[F] B) : (z g).val * ac0 g v.val = v.val := by
    have hd := hdeep g
    have h1 : v⁻¹ * z g * hac0_unit g v = 1 := Units.ext (by
      ext i j; by_contra hne
      have hsub : ((v⁻¹ * z g * hac0_unit g v).val - 1) i j ≠ 0 := sub_ne_zero.mpr hne
      have := hM i j
      exact hsub (hd i j (by omega)))
    have h2' : z g * hac0_unit g v = v := by
      have := congrArg (v * ·) h1; simpa [mul_assoc] using this
    exact congrArg Units.val h2'
  let a := a0 * v
  have hvP0 : v ∈ P0 := radSub_le_parabSub e hvN
  refine ⟨a, G.mul_mem ha0 hvP0.1, ha0_sep.mul hvs, ?_, v, hvN, rfl, ?_⟩
  · intro x hxG
    have heq : a0⁻¹ * (a * x * a⁻¹) * a0 = v * x * v⁻¹ := by dsimp [a]; group
    rw [heq]
    exact ⟨fun h => P0.mul_mem (P0.mul_mem hvP0 h) (P0.inv_mem hvP0),
      fun h => by have := P0.mul_mem (P0.mul_mem (P0.inv_mem hvP0) h) hvP0; simpa [mul_assoc] using this⟩
  · intro t
    let tB : Bˣ := Units.map (algebraMap F B).toMonoidHom t
    have htB_sep : RPar.sep F (WY.pt e tB) :=
      diag_sep (t := tB) ((separableClosure F B).algebraMap_mem t.val) e
    have ha_sep : RPar.sep F a.val := ha0_sep.mul hvs
    have hai_sep : RPar.sep F a.inv := by rw [← TcV.un_inv a]; exact ha_sep.inv a.isUnit
    refine ⟨(ha_sep.mul htB_sep).mul hai_sep, fun g => ?_⟩
    have hgtB : Units.map g.toRingHom.toMonoidHom tB = tB := Units.ext (g.commutes t.val)
    have htw0_v : tw0 g v.val = (z g).val * ac0 g v.val * (z g).inv := by
      simp only [ac0, Matrix.mul_assoc, (z g).val_inv, Matrix.mul_one]
      rw [← Matrix.mul_assoc (z g).val (z g).inv, (z g).val_inv, Matrix.one_mul]
    have htw0_vi : tw0 g v.inv = (z g).val * ac0 g v.inv * (z g).inv := by
      simp only [ac0, Matrix.mul_assoc, (z g).val_inv, Matrix.mul_one]
      rw [← Matrix.mul_assoc (z g).val (z g).inv, (z g).val_inv, Matrix.one_mul]
    have htw0_fix : tw0 g (v.val * WY.pt e tB * v.inv) = v.val * WY.pt e tB * v.inv := by
      rw [htw0_mul, htw0_mul, htw0_v, hz_eq g tB, hgtB, htw0_vi]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (z g).inv (z g).val, (z g).inv_val, Matrix.one_mul,
          ← Matrix.mul_assoc (z g).inv (z g).val, (z g).inv_val, Matrix.one_mul,
          ← Matrix.mul_assoc (z g).val (ac0 g v.val), hv_fix g]
      rw [show v.val * (WY.pt e tB * (ac0 g v.inv * (z g).inv)) =
            v.val * (WY.pt e tB * v.inv) by
          congr 1
          have h1 : ac0 g v.inv * (z g).inv = v.inv := by
            have hm1 : v.val * (ac0 g v.inv * (z g).inv) = 1 := by
              rw [← hv_fix g, Matrix.mul_assoc, ← Matrix.mul_assoc (ac0 g v.val),
                ← hac0_mul, v.val_inv, hac0_one, Matrix.one_mul, (z g).val_inv]
            calc ac0 g v.inv * (z g).inv
              = v.inv * (v.val * (ac0 g v.inv * (z g).inv)) := by
                  rw [← Matrix.mul_assoc, v.inv_val, Matrix.one_mul]
              _ = v.inv := by rw [hm1, Matrix.mul_one]
          exact congrArg (WY.pt e tB * ·) h1]
    have ha_val : a.val = a0.val * v.val := rfl
    have ha_inv : a.inv = v.inv * a0.inv :=
      congrArg Units.val (show (a0 * v)⁻¹ = v⁻¹ * a0⁻¹ by group)
    change tw g (a.val * WY.pt e tB * a.inv) = a.val * WY.pt e tB * a.inv
    rw [ha_val, ha_inv]
    have hconj : a0.inv * tw g (a0.val * (v.val * WY.pt e tB * v.inv) * a0.inv) * a0.val =
        v.val * WY.pt e tB * v.inv := htw0_fix
    have := congrArg (fun M => a0.val * M * a0.inv) hconj
    rw [show a0.val * (a0.inv * tw g (a0.val * (v.val * WY.pt e tB * v.inv) * a0.inv) * a0.val) * a0.inv =
      ((a0.val * a0.inv) * tw g (a0.val * (v.val * WY.pt e tB * v.inv) * a0.inv)) * (a0.val * a0.inv)
      by simp only [Matrix.mul_assoc], a0.val_inv, Matrix.one_mul, Matrix.mul_one] at this
    simpa only [Matrix.mul_assoc] using this

end DescentHelpers

end
end IRPC
