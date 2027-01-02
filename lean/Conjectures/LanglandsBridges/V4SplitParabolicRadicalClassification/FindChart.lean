import Mathlib
import Conjectures.LanglandsBridges.V4RationalParabolicRadicalConjugacy
import Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification.Alg
import Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification.Parabolic
import Conjectures.LanglandsBridges.V4SplitParabolicRadicalClassification.Classify

namespace SPRC
noncomputable section
open MvPolynomial Matrix Filter IntermediateField
open ResearchSupport.Defs.Ramanujan.C3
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

end DescentHelpers

end
end SPRC
