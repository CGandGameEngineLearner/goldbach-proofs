import New.Derivatives.Vacuum.CMPrimeTorsion
import New.Derivatives.Vacuum.MarkedWildKernelInterpolation

/-! # Generating a split Raynaud prime order by its integral Cartier character -/

noncomputable section
namespace New.Raynaud

open Algebra Polynomial IsLocalRing

private theorem decompose_generator {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {x : B} (gen : Algebra.adjoin R {x} = ⊤) (b : B) :
    ∃ (c : R) (t : B), b = algebraMap R B c + x * t := by
  have eq : Function.Surjective (aeval x : R[X] →ₐ[R] B) := by
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
  obtain ⟨q,rfl⟩ := eq b
  refine ⟨q.coeff 0,aeval x q.divX,?_⟩
  have obs := congrArg (aeval x : R[X] →ₐ[R] B) q.X_mul_divX_add
  simpa only [map_add,map_mul,aeval_X,aeval_C,add_comm] using obs.symm

/-- A Cartier character generates a one-coordinate finite local prime kernel as
soon as its difference from one and the parameter generate the same nonzero
proper ideal at an integral point. The cyclic relation puts a high power of
the parameter into the maximal ideal, allowing Nakayama over the base. -/
theorem adjoin_character_eq_top_of_prime_ray
    {R B : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
    (ε f : B →ₐ[R] R) {x y : B} (gen : Algebra.adjoin R {x} = ⊤)
    (augX : ε x = 0) (augY : ε y = 1) (p : ℕ) (hp : 2 ≤ p) {δ : R} (rel : x ^ p = δ • x)
    (nz : f x ≠ 0) (small : f x ∈ maximalIdeal R) (same : Associated (f x) (f y - 1)) :
    Algebra.adjoin R {y} = ⊤ := by
  obtain ⟨c,t,h⟩ := decompose_generator gen (y-1)
  have hc : c = 0 := by simpa [augX,augY] using (congrArg ε h).symm
  obtain ⟨d,b,ht⟩ := decompose_generator gen t
  have hy : y-1 = x * (algebraMap R B d + x * b) := by simpa [hc,ht] using h
  have eval : f y - 1 = f x * (d + f x * f b) := by simpa using congrArg f hy
  obtain ⟨u,hu⟩ := same
  have ud : d + f x * f b = (u : R) := mul_left_cancel₀ nz (eval.symm.trans hu.symm)
  have unit : IsUnit d := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have obs := congrArg (IsLocalRing.residue R) ud
    rw [map_add,map_mul,(IsLocalRing.residue_eq_zero_iff _).mpr small,zero_mul,add_zero] at obs
    exact obs.trans_ne ((u.isUnit.map _).ne_zero)
  have hδ : δ ∈ maximalIdeal R := by
    have hx : (f x) ^ p = δ * f x := by simpa [Algebra.smul_def] using congrArg f rel
    have eq : (f x) ^ (p - 1) = δ := by
      apply mul_right_cancel₀ nz
      rw [← pow_succ,show p-1+1 = p by omega,hx]
    rw [← eq]
    exact Ideal.pow_mem_of_mem _ small _ (by omega)
  let S := Algebra.adjoin R {y}
  let N := S.toSubmodule ⊔ maximalIdeal R • (⊤ : Submodule R B)
  let v := unit.unit
  let z : B := ((v⁻¹ : Rˣ) : R) • (y-1)
  have hzS : z ∈ S := S.smul_mem (S.sub_mem (Algebra.subset_adjoin (Set.mem_singleton _)) S.one_mem) _
  have form : z = x * (1 + x * (algebraMap R B (v⁻¹ : Rˣ) * b)) := by
    have hd : algebraMap R B (v⁻¹ : Rˣ) * algebraMap R B d = 1 := by
      rw [← map_mul,show ((v⁻¹ : Rˣ) : R) * d = 1 by rw [← unit.unit_spec]; exact v.inv_mul, map_one]
    rw [show z = algebraMap R B (v⁻¹ : Rˣ) * (y-1) from Algebra.smul_def _ _,hy]
    linear_combination x * hd
  have step (k : ℕ) (ih : ∀ b : B, x ^ (k+1) * b ∈ N) : ∀ b : B, x ^ k * b ∈ N := by
    have divis : x ∣ ((1 + x * (algebraMap R B (v⁻¹ : Rˣ) * b)) ^ k - 1) := by
      have di : x ∣ (1 + x * (algebraMap R B (v⁻¹ : Rˣ) * b)) - 1 := by simp
      simpa using di.trans (sub_dvd_pow_sub_pow _ 1 k)
    obtain ⟨w,hw⟩ := divis
    have power : z ^ k - x ^ k = x ^ (k+1) * w := by
      rw [form,mul_pow,pow_succ]
      linear_combination (x ^ k) * hw
    have hxk : x ^ k ∈ N := by
      have zz : z^k ∈ N := le_sup_left (a := S.toSubmodule) (b := maximalIdeal R • (⊤ : Submodule R B)) (S.pow_mem hzS k)
      have zsub : z ^ k - x ^ k ∈ N := power ▸ ih w
      simpa only [sub_sub_cancel] using N.sub_mem zz zsub
    intro q
    obtain ⟨c,t,hq⟩ := decompose_generator gen q
    have split : x^k * q = c • x^k + x^(k+1)*t := by rw [hq,pow_succ,Algebra.smul_def]; ring
    rw [split]
    exact N.add_mem (N.smul_mem c hxk) (ih t)
  have bottom (k : ℕ) (hkp : k ≤ p) : ∀ b : B, x ^ k * b ∈ N := by
    induction hkp using Nat.decreasingInduction with
    | self =>
      intro b
      rw [rel,smul_mul_assoc]
      exact le_sup_right (a := S.toSubmodule) (Submodule.smul_mem_smul hδ Submodule.mem_top)
    | of_succ k _ ih => exact step k ih
  have cover : (⊤ : Submodule R B) ≤ N := fun b _ ↦ by simpa using bottom 0 (Nat.zero_le _) b
  have all := Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    ((IsLocalRing.maximalIdeal_le_jacobson ⊥).trans Ideal.jacobson_bot.le) cover
  exact top_unique fun b _ ↦ all (Submodule.mem_top : b ∈ (⊤ : Submodule R B))

end New.Raynaud

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space New.Variety New.GeneralLevelSurj
open scoped Classical TensorProduct

private theorem generates_of_presentation {R B I : Type} [CommRing R] [CommRing B] [Algebra R B]
    {J : Ideal (MvPolynomial I R)} {x : I → B} (e : (MvPolynomial I R ⧸ J) ≃ₐ[R] B)
    (he : ∀ i, e (Ideal.Quotient.mk _ (MvPolynomial.X i)) = x i) :
    Algebra.adjoin R (Set.range x) = ⊤ := by
  let v := e.toAlgHom.comp (Ideal.Quotient.mkₐ R J)
  apply top_unique
  intro b ignored
  clear ignored
  obtain ⟨q,rfl⟩ := e.surjective b
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective q
  change v g ∈ Algebra.adjoin R (Set.range x)
  induction g using MvPolynomial.induction_on with
  | C r =>
    rw [show MvPolynomial.C r = algebraMap R _ r from rfl,v.commutes]
    exact (Algebra.adjoin R (Set.range x)).algebraMap_mem r
  | add f g hf hg => exact map_add v f g ▸ (Algebra.adjoin R _).add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul]
    apply (Algebra.adjoin R (Set.range x)).mul_mem hf
    rw [show v (MvPolynomial.X i) = x i from he i]
    exact Algebra.subset_adjoin (Set.mem_range_self i)

private theorem associated_of_same_norm {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {a b : embValRing (p := p)} (norm : ‖ιₚ (a : ℂ)‖ = ‖ιₚ (b : ℂ)‖) : Associated a b := by
  have dvd {t v : embValRing (p := p)} (h : ‖ιₚ (v : ℂ)‖ ≤ ‖ιₚ (t : ℂ)‖) : t ∣ v := by
    by_cases ht : (t : ℂ) = 0
    · have h0 := le_antisymm (by simpa [ht] using h : ‖ιₚ (v : ℂ)‖ ≤ 0) (norm_nonneg _)
      have eq : v = 0 := Subtype.ext ((map_eq_zero ιₚ).mp (norm_eq_zero.mp h0))
      simp [eq]
    · refine ⟨⟨(v : ℂ) / t, ?_⟩,Subtype.ext (by change (v : ℂ) = t * ((v : ℂ) / t); field_simp)⟩
      change ‖ιₚ ((v : ℂ) / t)‖ ≤ 1
      simpa [map_div₀,norm_div,div_le_one (norm_pos_iff.mpr ((map_ne_zero ιₚ).mpr ht))] using h
  exact associated_of_dvd_dvd (dvd norm.ge) (dvd norm.le)

/-- At a completely split prime selected by a CM tangent embedding, the
coordinate order of the actual Raynaud prime kernel is generated by one
integral group-like element. Its value on the marked generator is a primitive
p-th root. This proves the reverse inclusion of character orders in this
prime factor. -/
theorem exists_markedSplitPrime_cartierGenerator
    {k K : Type} [Field k] [NumberField k] [IsTotallyReal k] [Field K]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {P : Parameters k} {s : ℕ} [ModuleObj (𝓞 (P.E s)) M.group]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (mark : ∀ (a : 𝓞 (P.E s)) (γ : Unit → P.E s),
      u.expMap (realImage (a.val • γ)) = a • u.expMap (realImage γ))
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) M.group.hom)
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (hsplit : SplitsCompletely (P.E s) p)
    (τ : InfinitePlace (P.E s)) :
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase σ p)).obj M.group
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)),
      IsRaynaudPrimeKernel A w p (cmPrimeResidue p (Φ τ)) B j ∧
      ∃ (Ψ : AddChar (specOver R ℂ ⟶ A) ℂ) (y : B) (f : B →ₐ[R] ℂ),
        Algebra.adjoin R {y} = ⊤ ∧ New.Raynaud.affineCounit R B y = 1 ∧
        New.Raynaud.affineComul R B y = y ⊗ₜ[R] y ∧
        (∀ h : B →ₐ[R] ℂ, h y = Ψ (specOver.map h ≫ j)) ∧ IsPrimitiveRoot (f y) p := by
  intro w R A
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  obtain ⟨B,j,grp,modl,ker,r,χ,x,δ,card,present,lift,rel,values⟩ :=
    exists_markedPrimeKernel_torsion_radii u mark dim p (Φ τ)
  let := grp
  let := modl
  let := ker.1
  have above : (p : 𝓞 (P.E s)) ∈ w.asIdeal := natCast_mem_placeOfEmb _
  have size : Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p := by
    calc _ = w.asIdeal.absNorm := by rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
         _ = p := (hsplit w above).1
  have rr : (r : ℕ) = 1 := by
    apply (Nat.pow_right_injective hp.out.one_lt)
    change p ^ (r : ℕ) = p ^ 1
    exact card.symm.trans (size.trans (pow_one p).symm)
  have rr' : r = 1 := Subtype.ext rr
  subst r
  let : Subsingleton (Fin ((1 : ℕ+) : ℕ)) := inferInstanceAs (Subsingleton (Fin 1))
  have occ : (Finset.univ.filter fun t : InfinitePlace (P.E s) ↦
      ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (Φ t) a = reducedCMEmbedding p (Φ τ) a) = {τ} := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro eq
      apply (splitsCompletely_finPlacesAbove_props hsplit).1
      apply IsDedekindDomain.HeightOneSpectrum.ext
      ext a
      have cond (v : InfinitePlace (P.E s)) : reducedCMEmbedding p (Φ v) a = 0 ↔
          a ∈ (placeOfEmb (ιₚ.comp (Φ v))).asIdeal := by
        change cmPrimeResidue p (Φ v) (Ideal.Quotient.mk _ a) = 0 ↔ _
        rw [map_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
      rw [← cond, ← cond, eq a]
    · rintro rfl a
      rfl
  have eone : (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx ℤ = 1 := hsplit.ramificationIdx_eq_one above
  have pIsog (n : ℕ) := isIsogeny_globalOrderScalar A ((p : 𝓞 (P.E s)) ^ n) (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  obtain ⟨f,Ψ,T,t,hf,_,aug,group,read,root,hy⟩ :=
    ker.exists_detecting_cartier_tower above pIsog
  let y := t (T.character 1)
  refine ⟨B,j,grp,modl,ker,Ψ,y,f,?_,aug,group,read,root⟩
  let fc : B →ₐ[R] ℂ_[p] := (⟨ιₚ,fun _ ↦ rfl⟩ : ℂ →ₐ[R] ℂ_[p]).comp f
  have hn : fc ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) := by
    intro eq
    apply hf
    ext b
    exact ιₚ.injective (AlgHom.congr_fun eq b)
  have val := (values.2 fc hn (0 : Fin 1)).2
  have valx : fc (x (0 : Fin 1)) = ιₚ (f (x (0 : Fin 1))) := rfl
  rw [valx] at val
  have vx : -Real.logb p ‖ιₚ (f (x 0))‖ = 1 / ((p : ℝ)-1) := by
    simp [New.CarryWeight.radius,occ,eone] at val
    rw [one_div]
    convert val using 4
    congr 3
  have hx0 : f (x 0) ≠ 0 := fun zero ↦ (values.2 fc hn (0 : Fin 1)).1 (show ιₚ (f (x 0)) = 0 by rw [zero,map_zero])
  have hpos : 0 < ‖ιₚ (f (x 0))‖ := norm_pos_iff.mpr ((map_ne_zero ιₚ).mpr hx0)
  have hypos : 0 < ‖ιₚ (f y) - 1‖ := by
    apply norm_pos_iff.mpr
    intro eq
    have obs : f y = 1 := ιₚ.injective (by simpa using sub_eq_zero.mp eq)
    exact root.ne_one hp.out.one_lt obs
  have pp : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have nx : ‖ιₚ (f (x 0))‖ < 1 := by
    by_contra! ge
    have nonneg := Real.logb_nonneg pp ge
    linarith [one_div_pos.mpr (sub_pos.mpr pp)]
  have equal : ‖ιₚ (f (x 0))‖ = ‖ιₚ (f y)-1‖ := by
    apply (Real.strictMonoOn_logb pp).injOn hpos hypos
    change -Real.logb p ‖ιₚ (f y) - 1‖ = _ at hy
    exact neg_injective (vx.trans hy.symm)
  have int (b : B) : f b ∈ embValRing (p := p) := by
    obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((Algebra.IsIntegral.isIntegral (R := R) b).map f)
    rw [← hc]
    exact c.2
  let g : B →ₐ[R] R := ⟨f.toRingHom.codRestrict embValRing.toSubring int,fun _ ↦ Subtype.ext (f.commutes _)⟩
  obtain ⟨component,e,he⟩ := present
  have gen : Algebra.adjoin R {x 0} = ⊤ := by
    have one : Set.range x = {x 0} := by
      ext b
      constructor
      · rintro ⟨i,rfl⟩
        exact congrArg x (Subsingleton.elim i 0)
      · rintro rfl
        exact Set.mem_range_self 0
    rw [← one]
    exact generates_of_presentation e he
  have q := New.Raynaud.isUnit_card_units_of_embedding (cmPrimeResidue p (Φ τ))
  rw [_root_.Raynaud.card_units_cast] at q
  let := New.Raynaud.affineBialgebra R B
  have hxc := (component 0).symm ▸ (Submodule.mem_span_singleton_self (R := R) (x 0))
  have augX := (_root_.Raynaud.VectorSpaceAction.mem_component_iff _ q).mp hxc |>.1
  apply New.Raynaud.adjoin_character_eq_top_of_prime_ray (New.Raynaud.affineCounit R B) g gen augX aug p hp.out.two_le
  · exact (rel 0).trans (congrArg (fun i ↦ δ 0 • x i) (Subsingleton.elim _ 0))
  · exact fun eq ↦ hx0 (congrArg Subtype.val eq)
  · rw [Valuation.mem_maximalIdeal_iff]
    exact nx
  · apply associated_of_same_norm
    simpa [g,map_sub] using equal

end ERH.VacuumDescent.CubicalFibreModel
