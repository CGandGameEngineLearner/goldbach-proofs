-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.EntryCell.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 190fd647dc3b6d866567b273e9dd1516fc72237313cbc40b0b7359910546918e.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.EntryTorus
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootSubgroupLift

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing ResearchSupport.Defs.Ramanujan.PinOnlyC3

/-- Every element of `K₀ = AlgebraicClosure (ZMod p)` maps under `ι_E : K₀ →+* E` into
`constClosure E p t` (in fact some `𝔽_{p^(t*d)}`). -/
lemma K0_mem_constClosure {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E : Type} [Field E] [CharP E p]
    (ι_E : AlgebraicClosure (ZMod p) →+* E) (x : AlgebraicClosure (ZMod p)) :
    ∃ d : ℕ, 0 < d ∧ (ι_E x) ^ (p ^ (t * d)) = ι_E x := by
  have halg : IsAlgebraic (ZMod p) x :=
    Algebra.IsAlgebraic.isAlgebraic x
  haveI : FiniteDimensional (ZMod p) (IntermediateField.adjoin (ZMod p) ({x} : Set _)) :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  haveI : Finite (IntermediateField.adjoin (ZMod p) ({x} : Set _)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (IntermediateField.adjoin (ZMod p) ({x} : Set _)) := Fintype.ofFinite _
  obtain ⟨m, hm_pos, hcard⟩ := FiniteField.card (IntermediateField.adjoin (ZMod p) ({x} : Set _)) p
  have hx_pow : x ^ (p ^ m.val) = x := by
    let y : IntermediateField.adjoin (ZMod p) ({x} : Set _) := ⟨x, IntermediateField.subset_adjoin _ _ (by simp)⟩
    have h1 : y ^ Fintype.card (IntermediateField.adjoin (ZMod p) ({x} : Set _)) = y :=
      FiniteField.pow_card y
    have h2 : y ^ (p ^ m.val) = y := by rwa [hcard] at h1
    exact congrArg Subtype.val h2
  have hx_t : x ^ (p ^ (t * m.val)) = x := by
    have : ∀ k : ℕ, 0 < k → x ^ (p ^ (k * m.val)) = x := fun k hk => by
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hx_pow
        | succ k =>
          rw [show (k + 1 + 1) * m.val = (k + 1) * m.val + m.val by ring, pow_add, pow_mul, ih (Nat.succ_pos k), hx_pow]
    exact this t ht
  refine ⟨m.val, m.prop, ?_⟩
  have := congrArg ι_E hx_t
  rwa [map_pow] at this

/-- Build a `RingHom` from a `K₀`-matrix unit `(Matrix (Fin n) (Fin n) (Polynomial K₀))ˣ`
to `Polynomial kd` whenever every coefficient maps into `kd`. -/
lemma lift_poly_unit_kd {p t d₂ n : ℕ} [Fact p.Prime]
    {E : Type} [Field E] [CharP E p]
    (ι_E : AlgebraicClosure (ZMod p) →+* E)
    (U : (Matrix (Fin n) (Fin n) (Polynomial (AlgebraicClosure (ZMod p))))ˣ)
    (hpow : ∀ i j d,
      (ι_E ((U.val i j).coeff d)) ^ (p ^ (t * d₂)) = ι_E ((U.val i j).coeff d) ∧
      (ι_E ((U.inv i j).coeff d)) ^ (p ^ (t * d₂)) = ι_E ((U.inv i j).coeff d)) :
    let kd := finSubfieldA E p (t * d₂)
    ∃ U_kd : (Matrix (Fin n) (Fin n) (Polynomial kd))ˣ,
      (∀ i j d, ((U_kd.val i j).coeff d).1 = ι_E ((U.val i j).coeff d)) ∧
      (∀ i j d, ((U_kd.inv i j).coeff d).1 = ι_E ((U.inv i j).coeff d)) := by
  intro kd
  let liftP : ∀ (P : Polynomial (AlgebraicClosure (ZMod p))),
      (∀ d, (ι_E (P.coeff d)) ^ (p ^ (t * d₂)) = ι_E (P.coeff d)) → Polynomial kd := fun P hP =>
    ∑ d ∈ P.support, Polynomial.monomial d ⟨ι_E (P.coeff d), hP d⟩
  have hcoeff_lift : ∀ (P : Polynomial (AlgebraicClosure (ZMod p)))
      (hP : ∀ d, (ι_E (P.coeff d)) ^ (p ^ (t * d₂)) = ι_E (P.coeff d)) (d : ℕ),
      ((liftP P hP).coeff d).1 = ι_E (P.coeff d) := fun P hP d => by
    dsimp only [liftP]
    rw [show (∑ e ∈ P.support, Polynomial.monomial e (⟨ι_E (P.coeff e), hP e⟩ : kd)).coeff d =
        ∑ e ∈ P.support, (Polynomial.monomial e (⟨ι_E (P.coeff e), hP e⟩ : kd)).coeff d from
      map_sum (Polynomial.lcoeff kd d) _ _]
    by_cases hd : d ∈ P.support
    · rw [Finset.sum_eq_single d (fun e _ hne => by simp [Polynomial.coeff_monomial, hne])
        (fun hm => (hm hd).elim), Polynomial.coeff_monomial, Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun e he => by simp [Polynomial.coeff_monomial, show e ≠ d from fun h => hd (h ▸ he)],
        Polynomial.notMem_support_iff.mp hd, map_zero]; rfl
  let Mv : Matrix (Fin n) (Fin n) (Polynomial kd) := Matrix.of fun i j => liftP (U.val i j) (fun d => (hpow i j d).1)
  let Mi : Matrix (Fin n) (Fin n) (Polynomial kd) := Matrix.of fun i j => liftP (U.inv i j) (fun d => (hpow i j d).2)
  have hmap_v : Mv.map (Polynomial.mapRingHom kd.subtype) = U.val.map (Polynomial.mapRingHom ι_E) :=
    Matrix.ext fun i j => by
      rw [AddMonoidAlgebra.ext_iff]; apply Finsupp.ext; intro d
      change ((Mv i j).map kd.subtype).coeff d = ((U.val i j).map ι_E).coeff d
      rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact hcoeff_lift _ _ d
  have hmap_i : Mi.map (Polynomial.mapRingHom kd.subtype) = U.inv.map (Polynomial.mapRingHom ι_E) :=
    Matrix.ext fun i j => by
      rw [AddMonoidAlgebra.ext_iff]; apply Finsupp.ext; intro d
      change ((Mi i j).map kd.subtype).coeff d = ((U.inv i j).map ι_E).coeff d
      rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact hcoeff_lift _ _ d
  have hinj : Function.Injective (Polynomial.mapRingHom kd.subtype) :=
    Polynomial.map_injective kd.subtype kd.subtype_injective
  have hmul1 : Mv * Mi = 1 := by
    apply Matrix.ext; intro i j; apply hinj
    have h1 : (Mv * Mi).map (Polynomial.mapRingHom kd.subtype) = 1 := by
      have hm := (Polynomial.mapRingHom kd.subtype).mapMatrix.map_mul Mv Mi
      have hm2 := (Polynomial.mapRingHom ι_E).mapMatrix.map_mul U.val U.inv
      change (Mv * Mi).map (Polynomial.mapRingHom kd.subtype) =
        Mv.map (Polynomial.mapRingHom kd.subtype) * Mi.map (Polynomial.mapRingHom kd.subtype) at hm
      change (U.val * U.inv).map (Polynomial.mapRingHom ι_E) =
        U.val.map (Polynomial.mapRingHom ι_E) * U.inv.map (Polynomial.mapRingHom ι_E) at hm2
      rw [hm, hmap_v, hmap_i, ← hm2, U.val_inv]
      exact (Polynomial.mapRingHom ι_E).mapMatrix.map_one
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) (Polynomial E) => M i j) h1
    by_cases hij : i = j
    · subst hij; simpa [Matrix.map_apply, Matrix.one_apply] using h2
    · simpa [Matrix.map_apply, Matrix.one_apply_ne hij] using h2
  have hmul2 : Mi * Mv = 1 := by
    apply Matrix.ext; intro i j; apply hinj
    have h1 : (Mi * Mv).map (Polynomial.mapRingHom kd.subtype) = 1 := by
      have hm := (Polynomial.mapRingHom kd.subtype).mapMatrix.map_mul Mi Mv
      have hm2 := (Polynomial.mapRingHom ι_E).mapMatrix.map_mul U.inv U.val
      change (Mi * Mv).map (Polynomial.mapRingHom kd.subtype) =
        Mi.map (Polynomial.mapRingHom kd.subtype) * Mv.map (Polynomial.mapRingHom kd.subtype) at hm
      change (U.inv * U.val).map (Polynomial.mapRingHom ι_E) =
        U.inv.map (Polynomial.mapRingHom ι_E) * U.val.map (Polynomial.mapRingHom ι_E) at hm2
      rw [hm, hmap_i, hmap_v, ← hm2, U.inv_val]
      exact (Polynomial.mapRingHom ι_E).mapMatrix.map_one
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) (Polynomial E) => M i j) h1
    by_cases hij : i = j
    · subst hij; simpa [Matrix.map_apply, Matrix.one_apply] using h2
    · simpa [Matrix.map_apply, Matrix.one_apply_ne hij] using h2
  exact ⟨⟨Mv, Mi, hmul1, hmul2⟩, fun i j d => hcoeff_lift _ _ d, fun i j d => hcoeff_lift _ _ d⟩

/-- Transport a `RootMap` from `G₁ ≤ GL_n(K₀)` along `ι : K₀ →+* E` using its polynomial unit. -/
lemma rootMap_base_change {K₀ E : Type} [Field K₀] [IsAlgClosed K₀] [Field E] {n r : ℕ}
    (ι : K₀ →+* E) (G₁ : Subgroup (Matrix (Fin n) (Fin n) K₀)ˣ)
    (G₁E : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (hG₁_eq : ∀ g : (Matrix (Fin n) (Fin n) K₀)ˣ, g ∈ G₁ → ICv.mp ι g ∈ G₁E)
    (hG₁E_cl : ∀ y : (Matrix (Fin n) (Fin n) E)ˣ,
      (∀ f ∈ Ideal.map (MvPolynomial.map ι) (vanIdeal G₁), eval (matPt y) f = 0) → y ∈ G₁E)
    {T₁ : TorusChart r G₁} {T₁E : TorusChart r G₁E}
    {w₁ : Fin n → Fin r → ℤ}
    (ht₁ : ∀ t, (T₁.t t).val = torUnit w₁ t)
    (ht₁E : ∀ t, (T₁E.t t).val = torUnit w₁ t)
    {α : Fin r → ℤ} {u : K₀ → G₁}
    (hu : RootMap T₁ G₁ α (fun x => (u x).val)) :
    ∃ p : (Matrix (Fin n) (Fin n) (Polynomial K₀))ˣ,
      (∀ x : K₀, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p = (u x).val) ∧
      RootMap T₁E G₁E α (fun x => evalPolyUnit ι p x) := by
  obtain ⟨p, hp_ev, hp_wt⟩ := rootMap_poly_equivariant ht₁ hu
  have hp_E_mem : ∀ x : E, evalPolyUnit ι p x ∈ G₁E := fun x =>
    hG₁E_cl _ fun f hf => by
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun s a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf
      rintro _ ⟨q, hq, rfl⟩
      rw [eval_map]
      let sub : Bool × Fin n × Fin n → Polynomial K₀ := fun ⟨bl, i, j⟩ =>
        if bl then p.val i j else p.inv i j
      let Q : Polynomial K₀ := eval₂ Polynomial.C sub q
      have hQ0 : Q = 0 := Polynomial.funext fun t => by
        have h := MvPolynomial.hom_eval₂ q Polynomial.C (Polynomial.evalRingHom t) sub
        rw [show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K₀ from
          RingHom.ext fun r => by simp] at h
        change Polynomial.evalRingHom t Q = 0
        rw [show Q = eval₂ Polynomial.C sub q from rfl, h]
        have hpt : (fun z => Polynomial.evalRingHom t (sub z)) = matPt (u t).val := by
          funext ⟨bl, i, j⟩; have := hp_ev t; rcases bl
          · simpa [sub, matPt] using congrArg (fun M : (Matrix (Fin n) (Fin n) K₀)ˣ => M.inv i j) this
          · simpa [sub, matPt] using congrArg (fun M : (Matrix (Fin n) (Fin n) K₀)ˣ => M.val i j) this
        rw [hpt]; exact hq (u t).val (u t).2
      have hhom := MvPolynomial.hom_eval₂ q Polynomial.C (Polynomial.eval₂RingHom ι x) sub
      rw [show (Polynomial.eval₂RingHom ι x).comp Polynomial.C = ι from RingHom.ext fun r => by simp] at hhom
      have hpt : (fun z => Polynomial.eval₂RingHom ι x (sub z)) = matPt (evalPolyUnit ι p x) := by
        funext ⟨bl, i, j⟩; cases bl <;> rfl
      rw [hpt] at hhom
      rw [← hhom, show eval₂ Polynomial.C sub q = Q from rfl, hQ0, map_zero]
  have hadd : ∀ x y : E, evalPolyUnit ι p (x + y) = evalPolyUnit ι p x * evalPolyUnit ι p y := by
    intro x y
    apply Units.ext; apply Matrix.ext; intro i j
    let Q1 : MvPolynomial Bool K₀ :=
      (p.val i j).eval₂ C (X true + X false) -
        ∑ l : Fin n, ((p.val i l).eval₂ C (X true)) * ((p.val l j).eval₂ C (X false))
    have hQ1 : Q1 = 0 := by
      have hzero : ∀ a b : K₀, eval (fun bl => if bl = true then a else b) Q1 = 0 := fun a b => by
        let f_ev : Bool → K₀ := fun bl => if bl = true then a else b
        have hcomp_id : (eval f_ev).comp C = RingHom.id K₀ := RingHom.ext fun r => eval_C r
        have hm := congrArg (fun M : (Matrix (Fin n) (Fin n) K₀)ˣ => M.val i j)
          (show Units.map ((Polynomial.evalRingHom (a + b)).mapMatrix.toMonoidHom) p =
            Units.map ((Polynomial.evalRingHom a).mapMatrix.toMonoidHom) p *
            Units.map ((Polynomial.evalRingHom b).mapMatrix.toMonoidHom) p by
              rw [hp_ev, hp_ev, hp_ev]; exact hu.2.2.1 a b)
        simp only [Q1, map_sub, map_sum, map_mul, sub_eq_zero]
        have hL : eval f_ev ((p.val i j).eval₂ C (X true + X false)) =
            Polynomial.eval (a + b) (p.val i j) := by
          have h := Polynomial.hom_eval₂ (p.val i j) C (eval f_ev) (X true + X false)
          rw [h, hcomp_id]
          simp only [map_add, eval_X, f_ev, ite_true, Bool.false_eq_true, ite_false, Polynomial.eval₂_id]
        rw [hL]
        have hm' : Polynomial.eval (a + b) (p.val i j) =
            ∑ l : Fin n, Polynomial.eval a (p.val i l) * Polynomial.eval b (p.val l j) := hm
        rw [hm']; refine Finset.sum_congr rfl fun l _ => ?_
        have hA := Polynomial.hom_eval₂ (p.val i l) C (eval f_ev) (X true)
        have hB := Polynomial.hom_eval₂ (p.val l j) C (eval f_ev) (X false)
        rw [hA, hB, hcomp_id]
        simp only [eval_X, f_ev, ite_true, Bool.false_eq_true, ite_false, Polynomial.eval₂_id]
      exact MvPolynomial.funext fun g => by
        have := hzero (g true) (g false)
        rwa [show (fun bl : Bool => if bl = true then g true else g false) = g from funext fun bl => by cases bl <;> rfl] at this
    let f_xy : Bool → E := fun bl => if bl = true then x else y
    have hcomp_xy : (eval₂Hom ι f_xy).comp C = ι := RingHom.ext fun r => eval₂_C ι f_xy r
    have h := congrArg (eval₂ ι f_xy) hQ1
    rw [eval₂_zero, eval₂_sub, eval₂_sum, sub_eq_zero] at h
    have hL : eval₂ ι f_xy ((p.val i j).eval₂ C (X true + X false)) =
        Polynomial.eval₂ ι (x + y) (p.val i j) := by
      have hh := Polynomial.hom_eval₂ (p.val i j) C (eval₂Hom ι f_xy) (X true + X false)
      change eval₂Hom ι f_xy _ = _; rw [hh, hcomp_xy]; simp [f_xy]
    rw [hL] at h
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [eval₂_mul]
    have hA := Polynomial.hom_eval₂ (p.val i l) C (eval₂Hom ι f_xy) (X true)
    have hB := Polynomial.hom_eval₂ (p.val l j) C (eval₂Hom ι f_xy) (X false)
    change eval₂Hom ι f_xy _ * eval₂Hom ι f_xy _ = _
    rw [hA, hB]; simp only [hcomp_xy, eval₂Hom_X', f_xy, ite_true, Bool.false_eq_true, ite_false]; rfl
  have h0 : evalPolyUnit ι p 0 = 1 := by
    apply Units.ext; apply Matrix.ext; intro i j
    have hm := congrArg (fun M : (Matrix (Fin n) (Fin n) K₀)ˣ => M.val i j) ((hp_ev 0).trans hu.2.1)
    change Polynomial.eval₂ ι 0 (p.val i j) = _
    rw [← Polynomial.eval_map, show Polynomial.eval 0 (Polynomial.map ι (p.val i j)) =
      ι (Polynomial.eval 0 (p.val i j)) by rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]]
    change ι (Polynomial.eval 0 (p.val i j)) = (1 : Matrix (Fin n) (Fin n) E) i j
    rw [show Polynomial.eval 0 (p.val i j) = (1 : Matrix (Fin n) (Fin n) K₀) i j from hm]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  classical
  have hwt_E : ∀ (s : Fin r → Eˣ) (x : E),
      torUnit w₁ s * evalPolyUnit ι p x * (torUnit w₁ s)⁻¹ =
        evalPolyUnit ι p ((wtEval α s : E) * x) := fun s x => by
    have hdeg_wt : ∀ i j d, (p.val i j).coeff d ≠ 0 → w₁ i - w₁ j = (d : ℤ) • α := by
      have hp0 : p.val.map (Polynomial.eval 0) = 1 := by
        simpa using congrArg Units.val ((hp_ev 0).trans hu.2.1)
      have hp_ne : ∃ z : K₀, p.val.map (Polynomial.eval z) ≠ 1 := ⟨1, fun h1 => by
        obtain ⟨q, hq⟩ := hu.2.2.2.2.2.1
        have h01 : (1 : K₀) = 0 := (hq 1).symm.trans (by
          have h1' : (fun b : Fin n × Fin n => (u 1).val.val b.1 b.2) = fun b => (u 0).val.val b.1 b.2 := by
            rw [show (u 1).val.val = 1 from (congrArg Units.val (hp_ev 1)).symm.trans h1,
              show (u 0).val.val = 1 from congrArg Units.val hu.2.1]
          simpa [h1'] using hq 0)
        exact one_ne_zero h01⟩
      have htriv : Valuation K₀ (WithZero (Multiplicative ℤ)) :=
        { toFun := fun z => if z = 0 then 0 else 1
          map_zero' := by simp
          map_one' := by simp
          map_mul' := fun a b => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
          map_add_le_max' := fun a b => by
            by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a + b = 0 <;> simp [ha, hb, hab] }
      exact fun i j d hd => ((scale_poly_unit_to_oe htriv w₁ α hu.1 p hp0 hp_ne hp_wt).1 i j d hd).1
    apply Units.ext; apply Matrix.ext; intro i j
    change ((torUnit w₁ s).val * (evalPolyUnit ι p x).val * (torUnit w₁ s).inv) i j =
      Polynomial.eval₂ ι ((wtEval α s : E) * x) (p.val i j)
    rw [show (torUnit w₁ s).inv = Matrix.diagonal fun l => (((∏ a, s a ^ w₁ l a : Eˣ)⁻¹ : Eˣ) : E) from by
        have h1 : (torUnit w₁ s).val * Matrix.diagonal (fun l => (((∏ a, s a ^ w₁ l a : Eˣ)⁻¹ : Eˣ) : E)) = 1 := by
          change Matrix.diagonal (fun l => ((∏ a, s a ^ w₁ l a : Eˣ) : E)) *
            Matrix.diagonal (fun l => (((∏ a, s a ^ w₁ l a : Eˣ)⁻¹ : Eˣ) : E)) = 1
          rw [Matrix.diagonal_mul_diagonal]
          exact Matrix.ext fun a b => by
            by_cases h : a = b
            · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
            · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        have h2 := congrArg (fun M => (torUnit w₁ s).inv * M) h1
        rw [← Matrix.mul_assoc, (torUnit w₁ s).inv_val, Matrix.one_mul, Matrix.mul_one] at h2
        exact h2.symm,
      show (torUnit w₁ s).val = Matrix.diagonal fun l => ((∏ a, s a ^ w₁ l a : Eˣ) : E) from rfl,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [show (evalPolyUnit ι p x).val i j = Polynomial.eval₂ ι x (p.val i j) from rfl]
    change ((∏ a, s a ^ w₁ i a : Eˣ) : E) * Polynomial.eval₂ ι x (p.val i j) *
      (((∏ a, s a ^ w₁ j a : Eˣ)⁻¹ : Eˣ) : E) = _
    rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hw := hdeg_wt i j d (Polynomial.mem_support_iff.mp hd)
    have hchi : ((∏ a, s a ^ w₁ i a : Eˣ) : E) * ((∏ a, s a ^ w₁ j a : Eˣ)⁻¹ : E) =
        ((wtEval α s : E) ^ d) := by
      have hu' : (∏ a, s a ^ w₁ i a) * (∏ a, s a ^ w₁ j a)⁻¹ = wtEval α s ^ d := by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        change _ = (∏ a, s a ^ α a) ^ d
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← zpow_neg, ← zpow_add, show w₁ i a + -w₁ j a = (w₁ i - w₁ j) a from (sub_eq_add_neg _ _).symm,
          hw, Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
      rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, hu', Units.val_pow_eq_pow_val]
    rw [mul_pow, show (((∏ a, s a ^ w₁ j a : Eˣ)⁻¹ : Eˣ) : E) = ((∏ a, s a ^ w₁ j a : Eˣ) : E)⁻¹ from Units.val_inv_eq_inv_val _]
    calc
      ((∏ a, s a ^ w₁ i a : Eˣ) : E) * (ι ((p.val i j).coeff d) * x ^ d) *
          ((∏ a, s a ^ w₁ j a : Eˣ) : E)⁻¹
        = (((∏ a, s a ^ w₁ i a : Eˣ) : E) * ((∏ a, s a ^ w₁ j a : Eˣ) : E)⁻¹) *
            (ι ((p.val i j).coeff d) * x ^ d) := by ring
      _ = ι ((p.val i j).coeff d) * ((wtEval α s : E) ^ d * x ^ d) := by rw [hchi]; ring
  have hcoord : ∃ q : MvPolynomial (Fin n × Fin n) E,
      ∀ x : E, eval (fun b => (evalPolyUnit ι p x).val b.1 b.2) q = x := by
    obtain ⟨q, hq⟩ := hu.2.2.2.2.2.1
    refine ⟨MvPolynomial.map ι q, fun x => ?_⟩
    let Q : Polynomial K₀ := eval₂ Polynomial.C (fun b : Fin n × Fin n => p.val b.1 b.2) q - Polynomial.X
    have hQ0 : Q = 0 := Polynomial.funext fun t => by
      have h := MvPolynomial.hom_eval₂ q Polynomial.C (Polynomial.evalRingHom t) (fun b => p.val b.1 b.2)
      rw [show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K₀ from RingHom.ext fun r => by simp] at h
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_X, sub_eq_zero]
      rw [show Polynomial.eval t (eval₂ Polynomial.C (fun b => p.val b.1 b.2) q) =
        Polynomial.evalRingHom t (eval₂ Polynomial.C (fun b => p.val b.1 b.2) q) from rfl, h,
        show (fun b : Fin n × Fin n => Polynomial.evalRingHom t (p.val b.1 b.2)) =
          fun b => (u t).val.val b.1 b.2 from funext fun b =>
            congrArg (fun M : (Matrix (Fin n) (Fin n) K₀)ˣ => M.val b.1 b.2) (hp_ev t),
        Polynomial.eval_zero, sub_eq_zero]
      exact hq t
    have h := congrArg (Polynomial.eval₂ ι x) hQ0
    rw [Polynomial.eval₂_zero, Polynomial.eval₂_sub, Polynomial.eval₂_X, sub_eq_zero] at h
    have hh := MvPolynomial.hom_eval₂ q Polynomial.C (Polynomial.eval₂RingHom ι x) (fun b => p.val b.1 b.2)
    rw [show (Polynomial.eval₂RingHom ι x).comp Polynomial.C = ι from RingHom.ext fun r => by simp] at hh
    rw [eval_map]; exact hh.symm.trans h
  exact ⟨p, hp_ev, ⟨hu.1, h0, hadd, hp_E_mem,
    fun i j => ⟨(p.val i j).map ι, fun x => (Polynomial.eval_map (f := ι) (p := p.val i j) x).symm⟩,
    hcoord, fun s x => by rw [Units.ext (ht₁E s)]; exact hwt_E s x⟩⟩

/-- Given a `FullPair` `(U_E_raw, V_E_raw)` on `G₁E` and a `RootMap` pair `(U_E, V_E)` with the
same root `α` and `exchange` law `z = 1 + x * y`, prove `∃ s : Eˣ, U_E = U_E_raw (s * ·) ∧ V_E = V_E_raw (s⁻¹ * ·)`. -/
lemma match_fullPair_rootMaps {E : Type} [Field E] [IsAlgClosed E] {n r : ℕ}
    {G₁E : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}
    {T₁E : TorusChart r G₁E} {w₁ : Fin n → Fin r → ℤ}
    (ht₁E : ∀ t, (T₁E.t t).val = torUnit w₁ t)
    {α β : Fin r → ℤ} (hα : α ≠ 0) (hpair : PinCheck.dot α β = 2)
    {p₁ : Matrix (Fin n) (Fin n) E}
    {U_raw V_raw : E → G₁E}
    (hFP : PinFlag.FullPair T₁E w₁ α β p₁ U_raw V_raw)
    {U_E V_E : E → G₁E}
    (hU_E : RootMap T₁E G₁E α (fun x => (U_E x).val))
    (hV_E : RootMap T₁E G₁E (-α) (fun x => (V_E x).val))
    (hex : ∀ (x y : E) (z : Eˣ), z.val = 1 + x * y →
      (U_E x).val * (V_E y).val = (V_E (y / z.val)).val * torUnit w₁ (coEval β z) * (U_E (x / z.val)).val) :
    ∃ s : Eˣ, PinFlag.FullPair T₁E w₁ α β ((s : E) • p₁) U_E V_E := by
  classical
  have ray_full_eq : ∀ {W₁ W₂ : E → G₁E}, PinRigidity.Ray (PinRigidity.TSet G₁E w₁) W₁ →
      W₂ 0 = 1 → (∃ P, PinRigidity.Along W₂ P) →
      (∀ t ∈ PinRigidity.TSet G₁E w₁, ∀ a : E, PinRigidity.Scales W₁ t a → PinRigidity.Scales W₂ t a) →
      ∃ c : E, ∀ x : E, W₂ x = W₁ (c * x) := fun {W₁ W₂} hR hW20 hW2p hW2s => by
    obtain ⟨c, hc⟩ := hR.full W₂ hW20 hW2p hW2s
    refine ⟨c, fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx, mul_zero, hW20, hR.zero]
    · obtain ⟨t, ht, hsc⟩ := hR.scales x hx
      have hsc2 := hW2s t ht x hsc
      have h1 : t * W₂ 1 = W₂ x * t := by simpa [mul_one] using hsc2 1
      have h2 : t * W₁ c = W₁ (x * c) * t := hsc c
      rw [hc] at h1
      have h3 : W₂ x * t = W₁ (c * x) * t := h1.symm.trans (by rw [mul_comm c x]; exact h2)
      exact mul_right_cancel h3
  -- Match `U_E` with `U_raw` via `hFP.data.pos.full`!
  have hsc_U : ∀ t ∈ PinRigidity.TSet G₁E w₁, ∀ a : E,
      PinRigidity.Scales U_raw t a → PinRigidity.Scales U_E t a := by
    rintro t ⟨s, hs⟩ a hsc x
    have h2 := hU_E.2.2.2.2.2.2 s x
    have ht_eq : T₁E.t s = t.val := Units.ext ((ht₁E s).trans hs.symm)
    rw [ht_eq] at h2
    have hraw1 := hFP.pos.2.2.2.2.2.2 s 1
    rw [ht_eq, mul_one] at hraw1
    have h1 : (U_raw a).val = t.val * (U_raw 1).val * t.val⁻¹ := by
      have hm := congrArg (· * t.val⁻¹) (congrArg Subtype.val (hsc 1))
      simpa [mul_one, mul_assoc] using hm.symm
    have heq_a : (wtEval α s : E) = a := by
      have h3 : (U_raw a).val = (U_raw (wtEval α s : E)).val := h1.trans hraw1
      obtain ⟨q, hq⟩ := hFP.pos.2.2.2.2.2.1
      have hev : (fun b : Fin n × Fin n => (U_raw a).val.val b.1 b.2) =
          fun b => (U_raw (wtEval α s : E)).val.val b.1 b.2 := by rw [h3]
      exact ((hq (wtEval α s : E)).symm.trans (by rw [← hev]; exact hq a))
    exact Subtype.ext (show t.val * (U_E x).val = (U_E (a * x)).val * t.val by
      rw [← heq_a]; have := congrArg (· * t.val) h2; simpa [mul_assoc] using this)
  have hpoly_of_rm : ∀ {a : Fin r → ℤ} {W : E → G₁E},
      RootMap T₁E G₁E a (fun x => (W x).val) →
      ∃ P : Bool × Fin n × Fin n → MvPolynomial Unit E,
        ∀ (t : Unit → E) z, eval t (P z) = matPt (W (t ())).val z := by
    intro a W hW
    obtain ⟨pW, hpW, _⟩ := rootMap_poly_equivariant ht₁E hW
    refine ⟨fun z => Polynomial.eval₂ C (X ()) (if z.1 then pW.val z.2.1 z.2.2 else pW.inv z.2.1 z.2.2), fun t z => ?_⟩
    have h := Polynomial.hom_eval₂ (if z.1 then pW.val z.2.1 z.2.2 else pW.inv z.2.1 z.2.2) C (eval t) (X ())
    rw [show (eval t).comp C = RingHom.id E from RingHom.ext fun r => by simp] at h
    rw [h, eval_X]
    rcases z with ⟨bl, i, j⟩; have hp := hpW (t ()); cases bl
    · exact congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.inv i j) hp
    · exact congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.val i j) hp
  obtain ⟨sU, hsU⟩ := ray_full_eq hFP.data.pos (Subtype.ext hU_E.2.1) (hpoly_of_rm hU_E) hsc_U
  have hsU_ne : sU ≠ 0 := fun h0 => by
    obtain ⟨q, hq⟩ := hU_E.2.2.2.2.2.1
    have h1 := hsU 1; have h0' := hsU 0; rw [h0, zero_mul] at h1 h0'
    have hev : (fun b : Fin n × Fin n => (U_E 1).val.val b.1 b.2) =
        fun b => (U_E 0).val.val b.1 b.2 := by
      rw [show (U_E 1).val = (U_E 0).val from congrArg Subtype.val (h1.trans h0'.symm)]
    have hq1 : eval (fun b : Fin n × Fin n => (U_E 1).val.val b.1 b.2) q = 1 := hq 1
    have hq0 : eval (fun b : Fin n × Fin n => (U_E 0).val.val b.1 b.2) q = 0 := hq 0
    exact one_ne_zero (hq1.symm.trans (by rw [hev]; exact hq0))
  let s : Eˣ := Units.mk0 sU hsU_ne
  let hFP' := fullPair_scale hFP s
  -- Now `U_E = fun x => U_raw (s * x)`! Match `V_E` with `fun x => V_raw (s⁻¹ * x)`!
  have hsc_V : ∀ t ∈ PinRigidity.TSet G₁E w₁, ∀ a : E,
      PinRigidity.Scales (fun x => V_raw ((s⁻¹ : Eˣ).val * x)) t a → PinRigidity.Scales V_E t a := by
    rintro t ⟨r0, hr0⟩ a hsc x
    have ht_eq : T₁E.t r0 = t.val := Units.ext ((ht₁E r0).trans hr0.symm)
    have hraw1 := hFP'.neg.2.2.2.2.2.2 r0 1
    rw [ht_eq, mul_one] at hraw1
    have h2 := hV_E.2.2.2.2.2.2 r0 x
    rw [ht_eq] at h2
    have heq_a : (wtEval (-α) r0 : E) = a := by
      have h1 : (V_raw ((s⁻¹ : Eˣ).val * a)).val = t.val * (V_raw ((s⁻¹ : Eˣ).val * 1)).val * t.val⁻¹ := by
        have hm := congrArg (· * t.val⁻¹) (congrArg Subtype.val (hsc 1))
        simpa [mul_one, mul_assoc] using hm.symm
      have h3 : (V_raw ((s⁻¹ : Eˣ).val * a)).val = (V_raw ((s⁻¹ : Eˣ).val * (wtEval (-α) r0 : E))).val :=
        h1.trans hraw1
      obtain ⟨q, hq⟩ := hFP'.neg.2.2.2.2.2.1
      have hev : (fun b : Fin n × Fin n => (V_raw ((s⁻¹ : Eˣ).val * a)).val.val b.1 b.2) =
          fun b => (V_raw ((s⁻¹ : Eˣ).val * (wtEval (-α) r0 : E))).val.val b.1 b.2 := by rw [h3]
      exact (hq (wtEval (-α) r0 : E)).symm.trans (by rw [← hev]; exact hq a)
    exact Subtype.ext (show t.val * (V_E x).val = (V_E (a * x)).val * t.val by
      rw [← heq_a]; have := congrArg (· * t.val) h2; simpa [mul_assoc] using this)
  obtain ⟨sV, hsV⟩ := ray_full_eq hFP'.data.neg (Subtype.ext hV_E.2.1) (hpoly_of_rm hV_E) hsc_V
  -- Prove `sV = 1` using `pair_bruhat_unique` on the exchange law!
  have hsV_eq : sV = 1 := by
    let bad : Finset E := {0, -1, -sV⁻¹}
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset bad
    have hy0 : y ≠ 0 := fun h0 => hy (by simp [bad, h0])
    have hz1 : 1 + 1 * y ≠ 0 := fun h0 => hy (by
      simp only [bad, Finset.mem_insert, Finset.mem_singleton]
      right; left; linear_combination h0)
    have hz2 : 1 + 1 * (sV * y) ≠ 0 := fun h0 => by
      have hsV_ne : sV ≠ 0 := fun hz => by
        obtain ⟨q, hq⟩ := hV_E.2.2.2.2.2.1
        have h1 := hsV 1; have h0' := hsV 0; rw [hz, zero_mul] at h1 h0'
        have hev : (fun b : Fin n × Fin n => (V_E 1).val.val b.1 b.2) =
            fun b => (V_E 0).val.val b.1 b.2 := by
          rw [show (V_E 1).val = (V_E 0).val from congrArg Subtype.val (h1.trans h0'.symm)]
        have hq1 : eval (fun b : Fin n × Fin n => (V_E 1).val.val b.1 b.2) q = 1 := hq 1
        have hq0 : eval (fun b : Fin n × Fin n => (V_E 0).val.val b.1 b.2) q = 0 := hq 0
        exact one_ne_zero (hq1.symm.trans (by rw [hev]; exact hq0))
      exact hy (by
        simp only [bad, Finset.mem_insert, Finset.mem_singleton]
        right; right
        have h1 : sV * y = -1 := by linear_combination h0
        calc y = sV⁻¹ * (sV * y) := by field_simp [hsV_ne]
          _ = -sV⁻¹ := by rw [h1]; ring)
    have h1 := hex 1 y (Units.mk0 _ hz1) rfl
    have h2 := congrArg Subtype.val (hFP'.data.exchange 1 (sV * y) (Units.mk0 _ hz2) rfl)
    have hU_eq : ∀ x, (U_E x).val = (U_raw ((s : E) * x)).val := fun x => congrArg Subtype.val (hsU x)
    have hV_eq : ∀ x, (V_E x).val = (V_raw ((s⁻¹ : Eˣ).val * (sV * x))).val := fun x => congrArg Subtype.val (hsV x)
    rw [hU_eq, hV_eq, hV_eq, hU_eq] at h1
    have h3 := h1.symm.trans h2
    obtain ⟨pU, hpU_ev, hpU_wt⟩ := rootMap_poly_equivariant ht₁E hFP'.pos
    obtain ⟨pV, hpV_ev, hpV_wt⟩ := rootMap_poly_equivariant ht₁E hFP'.neg
    have htriv : Valuation E (WithZero (Multiplicative ℤ)) :=
      { toFun := fun z => if z = 0 then 0 else 1
        map_zero' := by simp
        map_one' := by simp
        map_mul' := fun a b => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
        map_add_le_max' := fun a b => by
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a + b = 0 <;> simp [ha, hb, hab] }
    have hpU0 : pU.val.map (Polynomial.eval 0) = 1 := by
      simpa using congrArg Units.val ((hpU_ev 0).trans hFP'.pos.2.1)
    have hpU_ne : ∃ z : E, pU.val.map (Polynomial.eval z) ≠ 1 := ⟨1, fun h1' => by
      obtain ⟨q, hq⟩ := hFP'.pos.2.2.2.2.2.1
      have hev : (fun b : Fin n × Fin n => (U_raw ((s : E) * 1)).val.val b.1 b.2) =
          fun b => (U_raw ((s : E) * 0)).val.val b.1 b.2 := by
        rw [show (U_raw ((s : E) * 1)).val.val = 1 from (congrArg Units.val (hpU_ev 1)).symm.trans h1',
          show (U_raw ((s : E) * 0)).val.val = 1 from congrArg Units.val hFP'.pos.2.1]
      exact one_ne_zero ((hq 1).symm.trans (by rw [hev]; exact hq 0))⟩
    have hpV0 : pV.val.map (Polynomial.eval 0) = 1 := by
      simpa using congrArg Units.val ((hpV_ev 0).trans hFP'.neg.2.1)
    have hpV_ne : ∃ z : E, pV.val.map (Polynomial.eval z) ≠ 1 := ⟨1, fun h1' => by
      obtain ⟨q, hq⟩ := hFP'.neg.2.2.2.2.2.1
      have hev : (fun b : Fin n × Fin n => (V_raw ((s⁻¹ : Eˣ).val * 1)).val.val b.1 b.2) =
          fun b => (V_raw ((s⁻¹ : Eˣ).val * 0)).val.val b.1 b.2 := by
        rw [show (V_raw ((s⁻¹ : Eˣ).val * 1)).val.val = 1 from (congrArg Units.val (hpV_ev 1)).symm.trans h1',
          show (V_raw ((s⁻¹ : Eˣ).val * 0)).val.val = 1 from congrArg Units.val hFP'.neg.2.1]
      exact one_ne_zero ((hq 1).symm.trans (by rw [hev]; exact hq 0))⟩
    have hUwt := (scale_poly_unit_to_oe htriv w₁ α hα pU hpU0 hpU_ne hpU_wt).1
    have hVwt := (scale_poly_unit_to_oe htriv w₁ (-α) (neg_ne_zero.mpr hα) pV hpV0 hpV_ne hpV_wt).1
    have hU_wt_all : ∀ x i j, (U_raw ((s : E) * x)).val.val i j ≠ 0 →
        ∃ d : ℕ, w₁ i - w₁ j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (U_raw ((s : E) * x)).val.val i j = 1) := by
      intro x i j hne
      have hev := congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.val i j) (hpU_ev x)
      rw [← hev] at hne ⊢
      change Polynomial.eval x (pU.val i j) ≠ 0 at hne
      rw [Polynomial.eval_eq_sum] at hne
      obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hw := hUwt i j d (left_ne_zero_of_mul hcd)
      refine ⟨d, hw.1, fun hd0 => ?_⟩
      subst hd0; obtain ⟨hij, hc0⟩ := hw.2 rfl
      refine ⟨hij, ?_⟩; subst hij
      change Polynomial.eval x (pU.val i i) = 1
      have hconst : pU.val i i = Polynomial.C 1 := Polynomial.ext fun e => by
        cases e with
        | zero => rw [Polynomial.coeff_C_zero, hc0]
        | succ e =>
          rw [Polynomial.coeff_C_succ]; by_contra h0
          have hw' := (hUwt i i (e + 1) h0).1; rw [sub_self] at hw'
          have := (smul_eq_zero.mp hw'.symm).resolve_right hα; omega
      rw [hconst, Polynomial.eval_C]
    have hU_diag : ∀ x i, (U_raw ((s : E) * x)).val.val i i = 1 := fun x i => by
      have hev := congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.val i i) (hpU_ev x)
      rw [← hev]
      have hconst : pU.val i i = Polynomial.C 1 := Polynomial.ext fun e => by
        cases e with
        | zero =>
          have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i i) hpU0
          simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
        | succ e =>
          rw [Polynomial.coeff_C_succ]; by_contra h0
          have hw' := (hUwt i i (e + 1) h0).1; rw [sub_self] at hw'
          have := (smul_eq_zero.mp hw'.symm).resolve_right hα; omega
      change Polynomial.eval x (pU.val i i) = 1; rw [hconst, Polynomial.eval_C]
    have hV_wt_all : ∀ x i j, (V_raw ((s⁻¹ : Eˣ).val * x)).val.val i j ≠ 0 →
        ∃ d : ℕ, w₁ i - w₁ j = -((d : ℤ) • α) ∧ (d = 0 → i = j ∧ (V_raw ((s⁻¹ : Eˣ).val * x)).val.val i j = 1) := by
      intro x i j hne
      have hev := congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.val i j) (hpV_ev x)
      rw [← hev] at hne ⊢
      change Polynomial.eval x (pV.val i j) ≠ 0 at hne
      rw [Polynomial.eval_eq_sum] at hne
      obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hw := hVwt i j d (left_ne_zero_of_mul hcd)
      refine ⟨d, by simpa [smul_neg] using hw.1, fun hd0 => ?_⟩
      subst hd0; obtain ⟨hij, hc0⟩ := hw.2 rfl
      refine ⟨hij, ?_⟩; subst hij
      change Polynomial.eval x (pV.val i i) = 1
      have hconst : pV.val i i = Polynomial.C 1 := Polynomial.ext fun e => by
        cases e with
        | zero => rw [Polynomial.coeff_C_zero, hc0]
        | succ e =>
          rw [Polynomial.coeff_C_succ]; by_contra h0
          have hw' := (hVwt i i (e + 1) h0).1; rw [sub_self] at hw'
          have := (smul_eq_zero.mp hw'.symm).resolve_right (neg_ne_zero.mpr hα); omega
      rw [hconst, Polynomial.eval_C]
    have hU_inj : Function.Injective (fun x => (U_raw ((s : E) * x)).val) := fun a b hab => by
      obtain ⟨q, hq⟩ := hFP'.pos.2.2.2.2.2.1
      have hev : (fun i : Fin n × Fin n => (U_raw ((s : E) * a)).val.val i.1 i.2) =
          fun i => (U_raw ((s : E) * b)).val.val i.1 i.2 := by
        funext i; exact congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.val i.1 i.2) hab
      exact (hq a).symm.trans (by rw [hev]; exact hq b)
    let bHom : Eˣ →* (Matrix (Fin n) (Fin n) E)ˣ :=
      { toFun := fun z => torUnit w₁ (coEval β z)
        map_one' := by apply Units.ext; apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [torUnit, diagUnit, coEval, h]
        map_mul' := fun z1 z2 => by
          apply Units.ext; apply Matrix.ext; intro i j
          by_cases h : i = j
          · subst h; simp only [torUnit, diagUnit, coEval, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
            rw [← Units.val_mul, ← Finset.prod_mul_distrib]
            congr 1; exact Finset.prod_congr rfl fun a _ => by rw [mul_zpow, mul_zpow]
          · simp [torUnit, diagUnit, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h] }
    have hb_V : ∀ (z : Eˣ) (y' : E),
        bHom z * (V_raw ((s⁻¹ : Eˣ).val * y')).val =
        (V_raw ((s⁻¹ : Eˣ).val * (y' / z.val ^ 2))).val * bHom z := fun z y' => by
      have h := hFP'.neg.2.2.2.2.2.2 (coEval β z) y'
      rw [Units.ext (ht₁E (coEval β z))] at h
      have hwt : (wtEval (-α) (coEval β z) : E) = z.val ^ (-(2 : ℤ)) := by
        change ((∏ a : Fin r, (z ^ β a) ^ (-α a) : Eˣ) : E) = _
        have hp : ∏ a : Fin r, (z ^ β a) ^ (-α a) = z ^ (-PinCheck.dot α β) := by
          trans ∏ a : Fin r, z ^ (-(α a * β a))
          · exact Finset.prod_congr rfl fun a _ => by rw [← zpow_mul]; congr 1; ring
          · have hp_zpow : ∀ (u : Finset (Fin r)) (g : Fin r → ℤ), ∏ a ∈ u, z ^ g a = z ^ ∑ a ∈ u, g a :=
              fun u g => by induction u using Finset.induction_on with
              | empty => simp
              | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
            rw [hp_zpow]; congr 1; simp [PinCheck.dot, Finset.sum_neg_distrib]
        rw [hp, hpair, Units.val_zpow_eq_zpow_val]
      rw [hwt, show z.val ^ (-(2 : ℤ)) * y' = y' / z.val ^ 2 by rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, div_eq_mul_inv, mul_comm]] at h
      have := congrArg (· * bHom z) h
      have hb_val : torUnit w₁ (coEval β z) = bHom z := rfl
      rw [hb_val] at this
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using this
    have h3' : (V_raw ((s⁻¹ : Eˣ).val * (sV * y / (1 + 1 * y)))).val * bHom (Units.mk0 _ hz1) *
          (U_raw ((s : E) * (1 / (1 + 1 * y)))).val =
        (V_raw ((s⁻¹ : Eˣ).val * (sV * y / (1 + 1 * (sV * y))))).val * bHom (Units.mk0 _ hz2) *
          (U_raw ((s : E) * (1 / (1 + 1 * (sV * y))))).val := by
      have hcor : (PinFlag.coroot T₁E β (Units.mk0 _ hz2)).val = bHom (Units.mk0 _ hz2) :=
        Units.ext (ht₁E (coEval β (Units.mk0 _ hz2)))
      have h3'' : (V_raw ((s⁻¹ : Eˣ).val * (sV * (y / (1 + 1 * y))))).val * bHom (Units.mk0 _ hz1) *
            (U_raw ((s : E) * (1 / (1 + 1 * y)))).val =
          (V_raw ((s⁻¹ : Eˣ).val * (sV * y / (1 + 1 * (sV * y))))).val * bHom (Units.mk0 _ hz2) *
            (U_raw ((s : E) * (1 / (1 + 1 * (sV * y))))).val := by
        simpa only [Subgroup.coe_mul, hcor, bHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0] using h3
      rwa [show sV * (y / (1 + 1 * y)) = sV * y / (1 + 1 * y) from (mul_div_assoc _ _ _).symm] at h3''
    have hbru := pair_bruhat_unique w₁ α β hpair
      (fun x => (U_raw ((s : E) * x)).val) (fun x => (V_raw ((s⁻¹ : Eˣ).val * x)).val)
      bHom bHom
      (fun a b => hFP'.pos.2.2.1 a b) hFP'.pos.2.1 hU_inj
      (fun a b => hFP'.neg.2.2.1 a b) hFP'.neg.2.1
      hU_wt_all hU_diag hV_wt_all
      (fun z i j hne => by by_contra h; exact hne (by change (Matrix.diagonal _ ) i j = 0; exact Matrix.diagonal_apply_ne _ h))
      (fun z i j hne => by by_contra h; exact hne (by change (Matrix.diagonal _ ) i j = 0; exact Matrix.diagonal_apply_ne _ h))
      hb_V
      (sV * y / (1 + 1 * y)) (1 / (1 + 1 * y)) (sV * y / (1 + 1 * (sV * y))) (1 / (1 + 1 * (sV * y)))
      (Units.mk0 _ hz1) (Units.mk0 _ hz2) h3'
    have hcross := (div_eq_div_iff hz1 hz2).mp hbru
    have hsy : sV * y = y := by linear_combination hcross
    exact mul_right_cancel₀ hy0 (by simpa using hsy)
  refine ⟨s, ?_⟩
  have hU_fn : U_E = fun x => U_raw ((s : E) * x) := funext hsU
  have hV_fn : V_E = fun x => V_raw ((s⁻¹ : Eˣ).val * x) := funext fun x => by
    have := hsV x; rw [hsV_eq, one_mul] at this; exact this
  rw [hU_fn, hV_fn]; exact hFP'

/-- Call `IsoPair.across` in both directions and prove the two homomorphisms are mutually
inverse via `PinDense.density`, producing a bi-polynomial `MulEquiv` `ψ : G₁ ≃* G₂`. -/
lemma bipoly_equiv_of_across {E : Type} [Field E] [IsAlgClosed E] {n m r : ℕ}
    {G₁ : Subgroup (Matrix (Fin n) (Fin n) E)ˣ}
    {G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ}
    {T₁ : TorusChart r G₁} {T₂ : TorusChart r G₂}
    {w₁ : Fin n → Fin r → ℤ} {w₂ : Fin m → Fin r → ℤ}
    {R : Finset ((Fin r → ℤ) × (Fin r → ℤ))}
    {Δ : Finset (Fin r → ℤ)} {β : (Fin r → ℤ) → (Fin r → ℤ)}
    {p₁ : (Fin r → ℤ) → Matrix (Fin n) (Fin n) E}
    {p₂ : (Fin r → ℤ) → Matrix (Fin m) (Fin m) E}
    {U₁ V₁ : (Fin r → ℤ) → E → G₁}
    {U₂ V₂ : (Fin r → ℤ) → E → G₂}
    {H : (Fin r → ℤ) →+ ℤ}
    (hM₁ : PinBundle.Model G₁ w₁ R) (ht₁ : ∀ t, (T₁.t t).val = torUnit w₁ t)
    (hM₂ : PinBundle.Model G₂ w₂ R) (ht₂ : ∀ t, (T₂.t t).val = torUnit w₂ t)
    (hreg₁ : ∀ x, Positive T₁ G₁ x → H x ≠ 0)
    (hreg₂ : ∀ x, Positive T₂ G₂ x → H x ≠ 0)
    (he₁ : ∀ x, x ∈ Δ ↔ FL.extreme (PinHeight.chamber T₁ H) x)
    (he₂ : ∀ x, x ∈ Δ ↔ FL.extreme (PinHeight.chamber T₂ H) x)
    (hβ : ∀ x ∈ Δ, (x, β x) ∈ R)
    (hFP₁ : ∀ x ∈ Δ, PinFlag.FullPair T₁ w₁ x (β x) (p₁ x) (U₁ x) (V₁ x))
    (hFP₂ : ∀ x ∈ Δ, PinFlag.FullPair T₂ w₂ x (β x) (p₂ x) (U₂ x) (V₂ x)) :
    ∃ (ψ : G₁ ≃* G₂)
      (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
      (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E),
      (∀ (x : G₁) i, matPt (ψ x).val i = eval (matPt x.val) (f_E i)) ∧
      (∀ (y : G₂) i, matPt (ψ.symm y).val i = eval (matPt y.val) (h_E i)) ∧
      (∀ t : Fin r → Eˣ, ∀ x : G₁, x.val.val = (torUnit w₁ t).val → (ψ x).val.val = (torUnit w₂ t).val) ∧
      (∀ x ∈ Δ, ∀ a, ψ (U₁ x a) = U₂ x a) ∧
      (∀ x ∈ Δ, ∀ a, ψ (V₁ x a) = V₂ x a) := by
  obtain ⟨e₁, P₁, hP₁, he₁_T, he₁_U, he₁_V⟩ :=
    IsoPair.across hM₁ ht₁ hM₂ ht₂ hreg₁ hreg₂ he₁ he₂ hβ hFP₁ hFP₂
  obtain ⟨e₂, P₂, hP₂, he₂_T, he₂_U, he₂_V⟩ :=
    IsoPair.across hM₂ ht₂ hM₁ ht₁ hreg₂ hreg₁ he₂ he₁ hβ hFP₂ hFP₁
  have hcomp_eval : ∀ {σ τ : Type} (Q : τ → MvPolynomial σ E) (R₀ : MvPolynomial τ E) (x : σ → E),
      eval x (eval₂ C Q R₀) = eval (fun j => eval x (Q j)) R₀ := fun Q R₀ x => by
    have h := MvPolynomial.hom_eval₂ R₀ C (eval x) Q
    rwa [show (eval x).comp C = RingHom.id E from RingHom.ext fun r => by simp] at h
  have hleft : ∀ x : G₁, e₂ (e₁ x) = x := fun x => by
    apply Subtype.ext; apply Units.ext
    have hpt : ∀ i : Bool × Fin n × Fin n, matPt (e₂ (e₁ x)).val i = matPt x.val i := fun i => by
      let Q : MvPolynomial (Bool × Fin n × Fin n) E := eval₂ C P₁ (P₂ i) - X i
      have h0 : eval (matPt x.val) Q = 0 :=
        PinDense.density hM₁ ht₁ ⟨H, hreg₁, fun a => (he₁ a).mpr⟩ hFP₁ Q (fun g hg => by
          have hsub : g ∈ {h : G₁ | e₂ (e₁ h) = h} → eval (matPt g.val) Q = 0 := fun hfix => by
            dsimp only [Q]
            rw [map_sub, hcomp_eval, eval_X,
              show (fun j => eval (matPt g.val) (P₁ j)) = matPt (e₁ g).val from funext (hP₁ g),
              show eval (matPt (e₁ g).val) (P₂ i) = matPt (e₂ (e₁ g)).val i from hP₂ (e₁ g) i, hfix, sub_self]
          apply hsub
          let K_fix : Subgroup G₁ :=
            { carrier := {h : G₁ | e₂ (e₁ h) = h}
              one_mem' := by change e₂ (e₁ 1) = 1; rw [map_one, map_one]
              mul_mem' := fun ha hb => by change e₂ (e₁ (_ * _)) = _; rw [map_mul, map_mul, ha, hb]
              inv_mem' := fun ha => by change e₂ (e₁ _⁻¹) = _; rw [map_inv, map_inv, ha] }
          have hle : Subgroup.closure (PinRigidity.generators (PinRigidity.TSet G₁ w₁) Δ U₁ V₁) ≤ K_fix :=
            (Subgroup.closure_le _).mpr fun h hh => by
              rcases hh with ht | ⟨a, ha, s, rfl | rfl⟩
              · obtain ⟨t, ht⟩ := ht
                change e₂ (e₁ h) = h
                have h1 := he₁_T t h ht
                have h2 := he₂_T t (e₁ h) h1
                exact Subtype.ext (Units.ext (h2.trans ht.symm))
              · change e₂ (e₁ (U₁ a s)) = U₁ a s; rw [he₁_U a ha s, he₂_U a ha s]
              · change e₂ (e₁ (V₁ a s)) = V₁ a s; rw [he₁_V a ha s, he₂_V a ha s]
          exact hle hg) x
      dsimp only [Q] at h0
      rw [map_sub, hcomp_eval, eval_X, sub_eq_zero,
        show (fun j => eval (matPt x.val) (P₁ j)) = matPt (e₁ x).val from funext (hP₁ x),
        show eval (matPt (e₁ x).val) (P₂ i) = matPt (e₂ (e₁ x)).val i from hP₂ (e₁ x) i] at h0
      exact h0
    apply Matrix.ext; intro r0 c0; exact hpt (true, r0, c0)
  have hright : ∀ y : G₂, e₁ (e₂ y) = y := fun y => by
    apply Subtype.ext; apply Units.ext
    have hpt : ∀ i : Bool × Fin m × Fin m, matPt (e₁ (e₂ y)).val i = matPt y.val i := fun i => by
      let Q : MvPolynomial (Bool × Fin m × Fin m) E := eval₂ C P₂ (P₁ i) - X i
      have h0 : eval (matPt y.val) Q = 0 :=
        PinDense.density hM₂ ht₂ ⟨H, hreg₂, fun a => (he₂ a).mpr⟩ hFP₂ Q (fun g hg => by
          have hsub : g ∈ {h : G₂ | e₁ (e₂ h) = h} → eval (matPt g.val) Q = 0 := fun hfix => by
            dsimp only [Q]
            rw [map_sub, hcomp_eval, eval_X,
              show (fun j => eval (matPt g.val) (P₂ j)) = matPt (e₂ g).val from funext (hP₂ g),
              show eval (matPt (e₂ g).val) (P₁ i) = matPt (e₁ (e₂ g)).val i from hP₁ (e₂ g) i, hfix, sub_self]
          apply hsub
          let K_fix : Subgroup G₂ :=
            { carrier := {h : G₂ | e₁ (e₂ h) = h}
              one_mem' := by change e₁ (e₂ 1) = 1; rw [map_one, map_one]
              mul_mem' := fun ha hb => by change e₁ (e₂ (_ * _)) = _; rw [map_mul, map_mul, ha, hb]
              inv_mem' := fun ha => by change e₁ (e₂ _⁻¹) = _; rw [map_inv, map_inv, ha] }
          have hle : Subgroup.closure (PinRigidity.generators (PinRigidity.TSet G₂ w₂) Δ U₂ V₂) ≤ K_fix :=
            (Subgroup.closure_le _).mpr fun h hh => by
              rcases hh with ht | ⟨a, ha, s, rfl | rfl⟩
              · obtain ⟨t, ht⟩ := ht
                change e₁ (e₂ h) = h
                have h1 := he₂_T t h ht
                have h2 := he₁_T t (e₂ h) h1
                exact Subtype.ext (Units.ext (h2.trans ht.symm))
              · change e₁ (e₂ (U₂ a s)) = U₂ a s; rw [he₂_U a ha s, he₁_U a ha s]
              · change e₁ (e₂ (V₂ a s)) = V₂ a s; rw [he₂_V a ha s, he₁_V a ha s]
          exact hle hg) y
      dsimp only [Q] at h0
      rw [map_sub, hcomp_eval, eval_X, sub_eq_zero,
        show (fun j => eval (matPt y.val) (P₂ j)) = matPt (e₂ y).val from funext (hP₂ y),
        show eval (matPt (e₂ y).val) (P₁ i) = matPt (e₁ (e₂ y)).val i from hP₁ (e₂ y) i] at h0
      exact h0
    apply Matrix.ext; intro r0 c0; exact hpt (true, r0, c0)
  let ψ : G₁ ≃* G₂ :=
    { toFun := e₁
      invFun := e₂
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul e₁ }
  exact ⟨ψ, P₁, P₂, fun x i => (hP₁ x i).symm, fun y i => (hP₂ y i).symm, he₁_T, he₁_U, he₁_V⟩

/-- `ι_E : AlgebraicClosure (ZMod p) →+* E` maps bijectively onto `constClosure E p t`. -/
def constClosureEquivK0 {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E : Type} [Field E] [CharP E p] [IsAlgClosed E]
    (ι_E : AlgebraicClosure (ZMod p) →+* E) :
    AlgebraicClosure (ZMod p) ≃+* constClosure E p t := by
  let f : AlgebraicClosure (ZMod p) →+* constClosure E p t :=
    ι_E.codRestrict (constClosure E p t) (fun x => K0_mem_constClosure ht ι_E x)
  refine RingEquiv.ofBijective f ⟨fun a b h => ι_E.injective (congrArg Subtype.val h), fun y => ?_⟩
  obtain ⟨d, hd, hy⟩ := y.2
  have hm : 0 < t * d := Nat.mul_pos ht hd
  let g : finSubfieldA (AlgebraicClosure (ZMod p)) p (t * d) → finSubfieldA E p (t * d) :=
    fun x => ⟨ι_E x.1, by change (ι_E x.1) ^ (p ^ (t * d)) = ι_E x.1; rw [← map_pow, x.2]⟩
  have hginj : Function.Injective g := fun a b h => Subtype.ext (ι_E.injective (congrArg Subtype.val h))
  letI : CharP (AlgebraicClosure (ZMod p)) p := by
    letI : Algebra (ZMod p) (AlgebraicClosure (ZMod p)) := (ZMod.castHom (dvd_refl p) _).toAlgebra
    exact charP_of_injective_ringHom (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))).injective p
  haveI : Finite (finSubfieldA (AlgebraicClosure (ZMod p)) p (t * d)) :=
    Nat.finite_of_card_ne_zero (by rw [card_finSubfieldA _ p (t * d) hm]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  haveI : Finite (finSubfieldA E p (t * d)) :=
    Nat.finite_of_card_ne_zero (by rw [card_finSubfieldA _ p (t * d) hm]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  letI := Fintype.ofFinite (finSubfieldA (AlgebraicClosure (ZMod p)) p (t * d))
  letI := Fintype.ofFinite (finSubfieldA E p (t * d))
  have hcard : Fintype.card (finSubfieldA (AlgebraicClosure (ZMod p)) p (t * d)) =
      Fintype.card (finSubfieldA E p (t * d)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_finSubfieldA _ p (t * d) hm, card_finSubfieldA _ p (t * d) hm]
  have hgsurj : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩ |>.2
  obtain ⟨x, hx⟩ := hgsurj ⟨y.1, hy⟩
  refine ⟨x.1, Subtype.ext (show ι_E x.1 = y.1 from congrArg Subtype.val hx)⟩

/-- Base-change the `exchange` identity `(U x)(V y) = (V (y/z)) (β^∨(z)) (U (x/z))` (`z = 1 + x*y`)
from `K₀` to any extension `E` via clearing denominators by `(1 + X₀ * X₁)^K`. -/
lemma rootPair_exchange_base_change {K₀ E : Type} [Field K₀] [IsAlgClosed K₀] [Field E]
    {n r : ℕ} (ι : K₀ →+* E)
    (pU pV : (Matrix (Fin n) (Fin n) (Polynomial K₀))ˣ)
    (w₁ : Fin n → Fin r → ℤ) (β : Fin r → ℤ)
    (hex : ∀ (x y : K₀) (z : K₀ˣ), z.val = 1 + x * y →
      evalPolyUnit (RingHom.id K₀) pU x * evalPolyUnit (RingHom.id K₀) pV y =
        evalPolyUnit (RingHom.id K₀) pV (y / z.val) * torUnit w₁ (coEval β z) *
          evalPolyUnit (RingHom.id K₀) pU (x / z.val)) :
    ∀ (x y : E) (z : Eˣ), z.val = 1 + x * y →
      evalPolyUnit ι pU x * evalPolyUnit ι pV y =
        evalPolyUnit ι pV (y / z.val) * torUnit w₁ (coEval β z) * evalPolyUnit ι pU (x / z.val) := by
  classical
  let K₁ : ℕ :=
    (Finset.univ.sup fun pr : Fin n × Fin n => (pU.val pr.1 pr.2).natDegree) ⊔
    (Finset.univ.sup fun pr : Fin n × Fin n => (pV.val pr.1 pr.2).natDegree)
  have hdegU : ∀ i j, ∀ d ∈ (pU.val i j).support, d ≤ K₁ := fun i j d hd =>
    le_trans (Polynomial.le_natDegree_of_mem_supp d hd)
      (le_trans (Finset.le_sup (f := fun pr : Fin n × Fin n => (pU.val pr.1 pr.2).natDegree) (Finset.mem_univ (i, j))) (le_max_left _ _))
  have hdegV : ∀ i j, ∀ d ∈ (pV.val i j).support, d ≤ K₁ := fun i j d hd =>
    le_trans (Polynomial.le_natDegree_of_mem_supp d hd)
      (le_trans (Finset.le_sup (f := fun pr : Fin n × Fin n => (pV.val pr.1 pr.2).natDegree) (Finset.mem_univ (i, j))) (le_max_right _ _))
  let wtβ : Fin n → ℤ := fun l => ∑ a : Fin r, β a * w₁ l a
  let K₂ : ℕ := Finset.univ.sup fun l : Fin n => (wtβ l).natAbs
  have hwt_bound : ∀ l : Fin n, 0 ≤ wtβ l + (K₂ : ℤ) := fun l => by
    have h1 : (wtβ l).natAbs ≤ K₂ := Finset.le_sup (f := fun l : Fin n => (wtβ l).natAbs) (Finset.mem_univ l)
    omega
  let eβ : Fin n → ℕ := fun l => (wtβ l + (K₂ : ℤ)).toNat
  have heβ_eq : ∀ l : Fin n, (eβ l : ℤ) = wtβ l + (K₂ : ℤ) := fun l =>
    Int.toNat_of_nonneg (hwt_bound l)
  let K : ℕ := K₁ + K₂ + K₁
  let zP : MvPolynomial Bool K₀ := 1 + X true * X false
  let clearP : Polynomial K₀ → MvPolynomial Bool K₀ → MvPolynomial Bool K₀ := fun P arg =>
    ∑ d ∈ P.support, C (P.coeff d) * arg ^ d * zP ^ (K₁ - d)
  have hev_clear : ∀ {R : Type} [Field R] (φ : K₀ →+* R) (x y : R) (z : Rˣ) (hz : z.val = 1 + x * y)
      (P : Polynomial K₀) (hP : ∀ d ∈ P.support, d ≤ K₁) (bl : Bool),
      eval₂ φ (fun b => if b then x else y) (clearP P (X bl)) =
        z.val ^ K₁ * Polynomial.eval₂ φ ((if bl then x else y) / z.val) P := by
    intro R _ φ x y z hz P hP bl
    have hzP : eval₂ φ (fun b => if b then x else y) zP = z.val := by simp [zP, hz]
    simp only [clearP, eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, hzP,
      Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [div_pow]
    have hle := hP d hd
    have hsplit : z.val ^ K₁ = z.val ^ d * z.val ^ (K₁ - d) := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsplit]
    have hzd : z.val ^ d ≠ 0 := pow_ne_zero d z.ne_zero
    field_simp [hzd]
  have hev_tor : ∀ {R : Type} [Field R] (z : Rˣ) (l : Fin n),
      (torUnit w₁ (coEval β z)).val l l * z.val ^ K₂ = z.val ^ (eβ l) := fun {R} _ z l => by
    have hp_zpow : ∀ (u : Finset (Fin r)) (g : Fin r → ℤ), ∏ a ∈ u, z ^ g a = z ^ ∑ a ∈ u, g a :=
      fun u g => by induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
    have h1 : (∏ a : Fin r, (z ^ β a) ^ w₁ l a) = z ^ wtβ l := by
      trans ∏ a : Fin r, z ^ (β a * w₁ l a)
      · exact Finset.prod_congr rfl fun a _ => (zpow_mul z _ _).symm
      · exact hp_zpow Finset.univ _
    simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
    rw [show ((∏ a : Fin r, coEval β z a ^ w₁ l a : Rˣ) : R) = z.val ^ wtβ l by
      change ((∏ a : Fin r, (z ^ β a) ^ w₁ l a : Rˣ) : R) = _
      rw [h1, Units.val_zpow_eq_zpow_val]]
    rw [← zpow_natCast z.val K₂, ← zpow_add₀ z.ne_zero, ← heβ_eq l, zpow_natCast]
  have hm_eq : ∀ (x y : K₀) (z : K₀ˣ), z.val = 1 + x * y → ∀ i j : Fin n,
      (∑ l : Fin n, Polynomial.eval x (pU.val i l) * Polynomial.eval y (pV.val l j)) =
        ∑ l : Fin n, (Polynomial.eval (y / z.val) (pV.val i l) * (torUnit w₁ (coEval β z)).val l l) *
          Polynomial.eval (x / z.val) (pU.val l j) := fun x y z hz i j => by
    have hm := congrArg (fun M : (Matrix (Fin n) (Fin n) K₀)ˣ => M.val i j) (hex x y z hz)
    change (∑ l : Fin n, Polynomial.eval₂ (RingHom.id K₀) x (pU.val i l) * Polynomial.eval₂ (RingHom.id K₀) y (pV.val l j)) =
      ∑ l : Fin n, (∑ s : Fin n, Polynomial.eval₂ (RingHom.id K₀) (y / z.val) (pV.val i s) *
        (torUnit w₁ (coEval β z)).val s l) * Polynomial.eval₂ (RingHom.id K₀) (x / z.val) (pU.val l j) at hm
    simp only [Polynomial.eval₂_id] at hm
    refine hm.trans (Finset.sum_congr rfl fun l _ => ?_)
    congr 1; exact Finset.sum_eq_single l (fun s _ hsl => by
      simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hsl]) (fun h => (h (Finset.mem_univ l)).elim)
  have hQ_zero : ∀ i j : Fin n,
      (zP ^ K * ∑ l : Fin n, (pU.val i l).eval₂ C (X true) * (pV.val l j).eval₂ C (X false) -
        ∑ l : Fin n, clearP (pV.val i l) (X false) * zP ^ (eβ l) * clearP (pU.val l j) (X true)) = 0 := by
    intro i j
    set Q : MvPolynomial Bool K₀ :=
      zP ^ K * ∑ l : Fin n, (pU.val i l).eval₂ C (X true) * (pV.val l j).eval₂ C (X false) -
        ∑ l : Fin n, clearP (pV.val i l) (X false) * zP ^ (eβ l) * clearP (pU.val l j) (X true)
    have hzP_ne : zP ≠ 0 := fun h0 => by
      have := congrArg (eval (fun _ : Bool => (0 : K₀))) h0
      simp [zP] at this
    have hprod_zero : zP * Q = 0 := MvPolynomial.funext fun g => by
      have hg : (fun b : Bool => if b then g true else g false) = g := funext fun b => by cases b <;> rfl
      rw [map_mul, map_zero, ← hg]
      by_cases hz : 1 + g true * g false = 0
      · have : eval (fun b : Bool => if b then g true else g false) zP = 0 := by simp [zP, hz]
        rw [this, zero_mul]
      · let z : K₀ˣ := Units.mk0 (1 + g true * g false) hz
        have hEV : eval (fun b : Bool => if b then g true else g false) Q = 0 := by
          have hev_p : ∀ (P : Polynomial K₀) (bl : Bool),
              eval (fun b : Bool => if b then g true else g false) (P.eval₂ C (X bl)) =
                Polynomial.eval (if bl then g true else g false) P := fun P bl => by
            have h := Polynomial.hom_eval₂ P C (eval (fun b : Bool => if b then g true else g false)) (X bl)
            rw [show (eval (fun b : Bool => if b then g true else g false)).comp C = RingHom.id K₀ from
              RingHom.ext fun r => by simp] at h
            rw [h]; simp
          have hzP_ev : eval (fun b : Bool => if b then g true else g false) zP = z.val := by simp [zP, z]
          have hm := hm_eq (g true) (g false) z rfl i j
          have hL : eval (fun b : Bool => if b then g true else g false)
              (zP ^ K * ∑ l : Fin n, (pU.val i l).eval₂ C (X true) * (pV.val l j).eval₂ C (X false)) =
              z.val ^ K * ∑ l : Fin n, Polynomial.eval (g true) (pU.val i l) * Polynomial.eval (g false) (pV.val l j) := by
            simp only [map_mul, map_pow, map_sum, hzP_ev]
            congr 1; exact Finset.sum_congr rfl fun l _ => by rw [hev_p, hev_p]; simp
          have hR : eval (fun b : Bool => if b then g true else g false)
              (∑ l : Fin n, clearP (pV.val i l) (X false) * zP ^ (eβ l) * clearP (pU.val l j) (X true)) =
              z.val ^ K * ∑ l : Fin n, (Polynomial.eval (g false / z.val) (pV.val i l) *
                (torUnit w₁ (coEval β z)).val l l) * Polynomial.eval (g true / z.val) (pU.val l j) := by
            simp only [map_sum, map_mul, map_pow, hzP_ev, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            have h1 := hev_clear (RingHom.id K₀) (g true) (g false) z rfl (pV.val i l) (hdegV i l) false
            have h2 := hev_clear (RingHom.id K₀) (g true) (g false) z rfl (pU.val l j) (hdegU l j) true
            change eval _ (clearP _ _) * z.val ^ eβ l * eval _ (clearP _ _) = _
            have h1' : eval (fun b : Bool => if b then g true else g false) (clearP (pV.val i l) (X false)) =
                z.val ^ K₁ * Polynomial.eval (g false / z.val) (pV.val i l) := by
              simpa [Polynomial.eval₂_id] using h1
            have h2' : eval (fun b : Bool => if b then g true else g false) (clearP (pU.val l j) (X true)) =
                z.val ^ K₁ * Polynomial.eval (g true / z.val) (pU.val l j) := by
              simpa [Polynomial.eval₂_id] using h2
            rw [h1', h2', ← hev_tor z l]
            dsimp only [K]; rw [pow_add, pow_add]; ring
          -- Note `torUnit` is diagonal so `((V * T) * U) i j = ∑ l, V i l * T l l * U l j`!
          have hL_eq : eval (fun b : Bool => if b then g true else g false) Q =
              z.val ^ K * ∑ l, Polynomial.eval (g true) (pU.val i l) * Polynomial.eval (g false) (pV.val l j) -
              z.val ^ K * ∑ l, (Polynomial.eval (g false / z.val) (pV.val i l) * (torUnit w₁ (coEval β z)).val l l) *
                Polynomial.eval (g true / z.val) (pU.val l j) := by
            rw [show Q = _ from rfl, map_sub, hL, hR]
          rw [hL_eq, ← hm, sub_self]
        rw [hEV, mul_zero]
    exact (mul_eq_zero.mp hprod_zero).resolve_left hzP_ne
  intro x y z hz
  apply Units.ext; apply Matrix.ext; intro i j
  have hev := congrArg (eval₂ ι (fun b : Bool => if b then x else y)) (hQ_zero i j)
  rw [eval₂_zero, eval₂_sub, sub_eq_zero] at hev
  have hev_p : ∀ (P : Polynomial K₀) (bl : Bool),
      eval₂ ι (fun b : Bool => if b then x else y) (P.eval₂ C (X bl)) =
        Polynomial.eval₂ ι (if bl then x else y) P := fun P bl => by
    have h := Polynomial.hom_eval₂ P C (eval₂Hom ι (fun b : Bool => if b then x else y)) (X bl)
    rw [show (eval₂Hom ι (fun b : Bool => if b then x else y)).comp C = ι from RingHom.ext fun r => by simp] at h
    change eval₂Hom ι _ _ = _; rw [h]; simp
  have hzP_ev : eval₂ ι (fun b : Bool => if b then x else y) zP = z.val := by simp [zP, hz]
  have hL : eval₂ ι (fun b : Bool => if b then x else y)
      (zP ^ K * ∑ l : Fin n, (pU.val i l).eval₂ C (X true) * (pV.val l j).eval₂ C (X false)) =
      z.val ^ K * (evalPolyUnit ι pU x * evalPolyUnit ι pV y).val i j := by
    simp only [eval₂_mul, eval₂_pow, eval₂_sum, hzP_ev]
    congr 1; change _ = ∑ l : Fin n, Polynomial.eval₂ ι x (pU.val i l) * Polynomial.eval₂ ι y (pV.val l j)
    exact Finset.sum_congr rfl fun l _ => by rw [hev_p, hev_p]; simp
  have hR : eval₂ ι (fun b : Bool => if b then x else y)
      (∑ l : Fin n, clearP (pV.val i l) (X false) * zP ^ (eβ l) * clearP (pU.val l j) (X true)) =
      z.val ^ K * (evalPolyUnit ι pV (y / z.val) * torUnit w₁ (coEval β z) * evalPolyUnit ι pU (x / z.val)).val i j := by
    simp only [eval₂_sum, eval₂_mul, eval₂_pow, hzP_ev]
    have hmat : (evalPolyUnit ι pV (y / z.val) * torUnit w₁ (coEval β z) * evalPolyUnit ι pU (x / z.val)).val i j =
        ∑ l : Fin n, (Polynomial.eval₂ ι (y / z.val) (pV.val i l) * (torUnit w₁ (coEval β z)).val l l) *
          Polynomial.eval₂ ι (x / z.val) (pU.val l j) := by
      change (∑ l : Fin n, (∑ s : Fin n, Polynomial.eval₂ ι (y / z.val) (pV.val i s) *
        (torUnit w₁ (coEval β z)).val s l) * Polynomial.eval₂ ι (x / z.val) (pU.val l j)) = _
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1; rw [Finset.sum_eq_single l (fun s _ hsl => by
        simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hsl]) (fun hm => (hm (Finset.mem_univ l)).elim)]
    rw [hmat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hev_clear ι x y z hz (pV.val i l) (hdegV i l) false,
      hev_clear ι x y z hz (pU.val l j) (hdegU l j) true, ← hev_tor z l]
    dsimp only [K]; rw [pow_add, pow_add]; simp only [Bool.false_eq_true, ite_false, ite_true]; ring
  rw [hL, hR] at hev
  exact mul_left_cancel₀ (pow_ne_zero K z.ne_zero) hev

/-- For a `RootMap` of nonzero root `α`, every entry with weight `w i - w j = α` is linear
`x ↦ c * x` (and `c ≠ 0` iff the pinning matrix entry is nonzero). -/
lemma rootMap_entry_linear_eq {K : Type} [Field K] [IsAlgClosed K] {m r : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ} {T : TorusChart r G}
    {w : Fin m → Fin r → ℤ} (ht : ∀ t, (T.t t).val = torUnit w t)
    {α : Fin r → ℤ} (hα : α ≠ 0) {u : K → G}
    (hu : RootMap T G α (fun x => (u x).val)) {i j : Fin m}
    (hw : w i - w j = α) :
    ∃ c : K, ∀ x : K, (u x).val.val i j = c * x := by
  classical
  obtain ⟨p, hp_ev, hp_wt⟩ := rootMap_poly_equivariant ht hu
  have hp0 : p.val.map (Polynomial.eval 0) = 1 :=
    Matrix.ext fun a b => congrArg (fun M : (Matrix (Fin m) (Fin m) K)ˣ => M.val a b) ((hp_ev 0).trans hu.2.1)
  have hp_ne : ∃ z : K, p.val.map (Polynomial.eval z) ≠ 1 := ⟨1, fun h1 => by
    obtain ⟨q, hq⟩ := hu.2.2.2.2.2.1
    have hev : (fun b : Fin m × Fin m => (u 1).val.val b.1 b.2) = fun b => (u 0).val.val b.1 b.2 := by
      rw [show (u 1).val.val = 1 from (congrArg Units.val (hp_ev 1)).symm.trans h1,
        show (u 0).val.val = 1 from congrArg Units.val hu.2.1]
    have hq1 : eval (fun b : Fin m × Fin m => (u 1).val.val b.1 b.2) q = 1 := hq 1
    have hq0 : eval (fun b : Fin m × Fin m => (u 0).val.val b.1 b.2) q = 0 := hq 0
    exact one_ne_zero (hq1.symm.trans (by rw [hev]; exact hq0))⟩
  have htriv : Valuation K (WithZero (Multiplicative ℤ)) :=
    { toFun := fun z => if z = 0 then 0 else 1
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun a b => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      map_add_le_max' := fun a b => by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a + b = 0 <;> simp [ha, hb, hab] }
  have hwt := (scale_poly_unit_to_oe htriv w α hα p hp0 hp_ne hp_wt).1
  refine ⟨(p.val i j).coeff 1, fun x => ?_⟩
  have hmono : p.val i j = Polynomial.C ((p.val i j).coeff 1) * Polynomial.X :=
    Polynomial.ext fun d => by
      by_cases hd : d = 1
      · subst hd; simp
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one hd, mul_zero]
        by_contra hne
        have h1 := (hwt i j d hne).1
        rw [hw] at h1
        have h2 : ((d : ℤ) - 1) • α = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
        have h3 := (smul_eq_zero.mp h2).resolve_right hα
        omega
  have hev := congrArg (fun M : (Matrix (Fin m) (Fin m) K)ˣ => M.val i j) (hp_ev x)
  rw [← hev]; change Polynomial.eval x (p.val i j) = _
  rw [hmono]; simp

/-- Every pinning matrix `p ≠ 0` of weight `α` has some nonzero entry `(i, j)` with `w i - w j = α`. -/
lemma pinning_exists_ne_zero {K : Type} [Field K] [IsAlgClosed K] {m r : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ} {T : TorusChart r G}
    {w : Fin m → Fin r → ℤ} (ht : ∀ t, (T.t t).val = torUnit w t)
    {α : Fin r → ℤ} {Y : Matrix (Fin m) (Fin m) K}
    (hpin : Orbit4.pinning G w α Y) :
    ∃ i j : Fin m, Y i j ≠ 0 ∧ w i - w j = α := by
  have hne : Y ≠ 0 := ((PinLines.pin_iff ht).mp hpin).1
  have hwt := (PinMatrix.weight_iff T.t ht α Y).mpr ((PinLines.pin_iff ht).mp hpin).2.2
  have ⟨i, j, hij⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra h; push Not at h; exact hne (Matrix.ext h)
  exact ⟨i, j, hij, hwt i j hij⟩

end
end V4UMPA
