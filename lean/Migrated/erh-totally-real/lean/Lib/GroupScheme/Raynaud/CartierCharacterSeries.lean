import Lib.General.Algebra.AdicCompletion
import Lib.GroupScheme.Raynaud.CartierFormalCharacter
import Lib.Shimura.AbelianScheme.FormalPoint

/-! # Representing the detecting character on the completed formal chart

The n-th mixed jet reads a coefficient of total degree d modulo I^(n-d).
The coefficient ideal and its multiplication are adapted from the
release proof in UnramifiedDepth/MemPowIffCoeffMem. -/

noncomputable section

namespace New.Raynaud.CartierTorsionTower

open MvPowerSeries CategoryTheory AlgebraicGeometry

section Jets
variable {R ι : Type} [CommRing R]

/-- Degree and coefficient precision of the mixed adic jets. -/
def jetIdeal (I : Ideal R) (n : ℕ) : Ideal (MvPowerSeries ι R) where
  carrier := {f | ∀ e : ι →₀ ℕ, coeff e f ∈ I ^ (n - e.degree)}
  add_mem' := by
    intro f g hf hg e
    rw [map_add (f := _)]
    exact Ideal.add_mem _ (hf e) (hg e)
  zero_mem' := by
    intro e
    simp
  smul_mem' := by
    intro c f hf e
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ?_ (hf p.2))
    have : e.degree = p.1.degree + p.2.degree := by rw [← hp, map_add (f := _)]
    omega

private theorem mem_jetIdeal {I : Ideal R} {n : ℕ} {f : MvPowerSeries ι R} :
    f ∈ jetIdeal I n ↔ ∀ e : ι →₀ ℕ, coeff e f ∈ I ^ (n - e.degree) := Iff.rfl

private theorem jetIdeal_mul_le (I : Ideal R) (a b : ℕ) :
    jetIdeal (ι := ι) I a * jetIdeal I b ≤ jetIdeal I (a + b) := by
  classical
  rw [Ideal.mul_le]
  intro f hf g hg
  rw [mem_jetIdeal] at hf hg ⊢
  intro e
  rw [coeff_mul]
  refine Ideal.sum_mem _ (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 := Ideal.mul_mem_mul (hf p.1) (hg p.2)
  rw [← pow_add] at h1
  refine Ideal.pow_le_pow_right ?_ h1
  have : e.degree = p.1.degree + p.2.degree := by rw [← hp, map_add (f := _)]
  omega


theorem jetIdeal_antitone (I : Ideal R) {m n : ℕ} (h : m ≤ n) :
    jetIdeal (ι := ι) I n ≤ jetIdeal I m := fun _ hf d ↦
  Ideal.pow_le_pow_right (Nat.sub_le_sub_right h _) (hf d)

theorem jetIdeal_pow_le (I : Ideal R) (n : ℕ) :
    jetIdeal (ι := ι) I 1 ^ n ≤ jetIdeal I n := by
  induction n with
  | zero => intro f _ d; simp
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (jetIdeal_mul_le I n 1)

theorem jetIdeal_one_mem (I : Ideal R) {f : MvPowerSeries ι R}
    (hf : constantCoeff f ∈ I) : f ∈ jetIdeal I 1 := by
  intro d
  by_cases h : d = 0
  · simpa [h,coeff_zero_eq_constantCoeff_apply] using hf
  · have hd : 1 ≤ d.degree := Nat.one_le_iff_ne_zero.mpr ((Finsupp.degree_eq_zero_iff d).not.mpr h)
    simp [Nat.sub_eq_zero_of_le hd]

/-- A reading of the second mixed jet depends only on the value at the
origin and the differential there. This formula holds over any base ring. -/
theorem apply_eq_first_order [Fintype ι] {B : Type} [CommRing B] [Algebra R B]
    (I : Ideal R) (q : MvPowerSeries ι R →ₐ[R] B)
    (hq : ∀ G ∈ jetIdeal I 2, q G = 0) (F : MvPowerSeries ι R) :
    q F = algebraMap R B (constantCoeff F) +
      ∑ j, algebraMap R B (coeff (Finsupp.single j 1) F) * q (X j) := by
  classical
  let T := C (constantCoeff F) + ∑ j : ι, C (coeff (Finsupp.single j 1) F) * X j
  have tail : F - T ∈ jetIdeal I 2 := by
    intro e
    by_cases h : 2 ≤ e.degree
    · simp [Nat.sub_eq_zero_of_le h]
    by_cases zero : e.degree = 0
    · obtain rfl := (Finsupp.degree_eq_zero_iff e).mp zero
      simp [T,coeff_zero_eq_constantCoeff_apply]
    have one : e ∈ {d : ι →₀ ℕ | d.degree = 1} := show e.degree = 1 by omega
    rw [← Finsupp.range_single_one] at one
    obtain ⟨k,rfl⟩ := one
    simp [T,coeff_C,coeff_C_mul,coeff_X,Finsupp.single_eq_single_iff]
  have eq := hq _ tail
  rw [map_sub,sub_eq_zero] at eq
  rw [eq]
  simp only [T,map_add,map_sum,map_mul]
  simp only [c_eq_algebraMap,q.commutes]

/-- The mixed jets determine all coefficients, and a compatible system of
jets over an I-adically complete ring comes from exactly one series. -/
theorem existsUnique_series_of_mixedJets (I : Ideal R) [IsAdicComplete I R]
    (c : ∀ n, MvPowerSeries ι R ⧸ jetIdeal I n)
    (hc : ∀ {m n : ℕ} (h : m ≤ n), Ideal.Quotient.factor (jetIdeal_antitone I h) (c n) = c m) :
    ∃! F : MvPowerSeries ι R, ∀ n, Ideal.Quotient.mk (jetIdeal I n) F = c n := by
  choose r hr using fun n ↦ Ideal.Quotient.mk_surjective (c n)
  have diff {m n : ℕ} (h : m ≤ n) : r m - r n ∈ jetIdeal I m := by
    apply Ideal.Quotient.eq.mp
    rw [hr m,← hc h,← hr n,Ideal.Quotient.factor_mk]
  have coeff_diff {m n : ℕ} (h : m ≤ n) (e : ι →₀ ℕ) :
      coeff e (r m) - coeff e (r n) ∈ I ^ (m - e.degree) := by
    simpa only [map_sub] using diff h e
  have modEq (n : ℕ) (x y : R) :
      x ≡ y [SMOD (I ^ n • ⊤ : Ideal R)] ↔ x - y ∈ I ^ n := by
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
  choose L hL using fun e : ι →₀ ℕ ↦ (inferInstance : IsPrecomplete I R).prec
    (f := fun n : ℕ ↦ coeff e (r (n + e.degree))) (fun {m n} h ↦ (modEq _ _ _).mpr
      (by simpa using coeff_diff (Nat.add_le_add_right h e.degree) e))
  let F : MvPowerSeries ι R := L
  have repr (n : ℕ) : Ideal.Quotient.mk (jetIdeal I n) F = c n := by
    rw [← hr n,eq_comm]
    apply Ideal.Quotient.eq.mpr
    intro e
    have h₁ := (modEq _ _ _).mp (hL e (n - e.degree))
    have h₂ := coeff_diff (show n ≤ n - e.degree + e.degree by omega) e
    rw [map_sub,show coeff e F = L e from rfl]
    simpa only [sub_add_sub_cancel] using add_mem h₂ h₁
  refine ⟨F,repr,fun G hG ↦ ?_⟩
  ext e
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  apply (modEq _ _ _).mpr
  have eq := (hG (n + e.degree)).trans (repr _).symm
  simpa only [map_sub,Nat.add_sub_cancel] using (Ideal.Quotient.eq.mp eq : G - F ∈ jetIdeal I _) e

open Finsupp

private def chosenIndex (d : ι →₀ ℕ) (k : ι) : ι :=
  if h : d.support.Nonempty then h.choose else k

private theorem chosenIndex_eq (d : ι →₀ ℕ) (h : d ≠ 0) (k k' : ι) : chosenIndex d k = chosenIndex d k' := by
  have h' : d.support.Nonempty := Finsupp.support_nonempty_iff.2 h
  simp [chosenIndex, h']

private theorem chosenIndex_mem (d : ι →₀ ℕ) (h : d ≠ 0) (k : ι) : chosenIndex d k ∈ d.support := by
  have h' : d.support.Nonempty := Finsupp.support_nonempty_iff.2 h
  rw [chosenIndex, dite_eq_left h']
  exact h'.choose_spec

private def coordinateQuotient [DecidableEq ι] (f : MvPowerSeries ι R) (k : ι) : MvPowerSeries ι R :=
  fun e => if chosenIndex (e + single k 1) k = k then coeff (e + single k 1) f else 0

private theorem coeff_coordinateQuotient [DecidableEq ι] (f : MvPowerSeries ι R) (k : ι) (e : ι →₀ ℕ) :
    coeff e (coordinateQuotient f k) = if chosenIndex (e + single k 1) k = k then coeff (e + single k 1) f else 0 := by
  rw [coeff_apply]
  rfl

private theorem splitConstant [Fintype ι] [DecidableEq ι] (f : MvPowerSeries ι R) :
    f = C (coeff 0 f) + ∑ k, X k * coordinateQuotient f k := by
  classical
  ext d
  rw [map_add (f := _), map_sum, coeff_C]
  simp_rw [X, coeff_monomial_mul, one_mul, coeff_coordinateQuotient]
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [ite_eq_right hd, zero_add]
    obtain ⟨k0, -⟩ := Finsupp.support_nonempty_iff.2 hd
    have hterm : ∀ k, (if single k 1 ≤ d then
        (if chosenIndex (d - single k 1 + single k 1) k = k then coeff (d - single k 1 + single k 1) f
          else 0) else 0) = if chosenIndex d k0 = k then coeff d f else 0 := by
      intro k
      by_cases hk : single k 1 ≤ d
      · rw [ite_eq_left hk, tsub_add_cancel_of_le hk, chosenIndex_eq d hd k k0]
      · rw [ite_eq_right hk, ite_eq_right]
        rintro rfl
        apply hk
        rw [Finsupp.single_le_iff]
        have := chosenIndex_mem d hd k0
        rw [Finsupp.mem_support_iff] at this
        omega
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq]
    simp

/-- Values on the variables determine an algebra map as soon as their
images generate a nilpotent ideal. This includes arbitrary coefficient rings. -/
theorem algHom_ext_of_nilpotent_variables [Fintype ι] {D : Type} [CommRing D] [Algebra R D]
    (e f : MvPowerSeries ι R →ₐ[R] D) (N : Ideal D) (nil : IsNilpotent N)
    (small : ∀ i, e (X i) ∈ N) (eqX : ∀ i, e (X i) = f (X i)) : e = f := by
  classical
  have depth (n : ℕ) (F : MvPowerSeries ι R) : e F - f F ∈ N ^ n := by
    induction n generalizing F with
    | zero => simp
    | succ n ih =>
      rw [splitConstant F, map_add, map_add, map_sum, map_sum,
        show e (C (coeff 0 F)) = f (C (coeff 0 F)) from (e.commutes _).trans (f.commutes _).symm,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, pow_succ']
      apply Ideal.sum_mem
      intro i _
      rw [map_mul,map_mul,← eqX,← mul_sub]
      exact Ideal.mul_mem_mul (small i) (ih _)
  obtain ⟨n,hn⟩ := nil
  change N ^ n = ⊥ at hn
  ext1 F
  exact sub_eq_zero.mp (show e F - f F ∈ (⊥ : Ideal D) by rw [← hn]; exact depth n F)

private theorem mem_pow_of_coeff [Finite ι] (I : Ideal R) (n : ℕ) (f : MvPowerSeries ι R)
    (hf : ∀ e : ι →₀ ℕ, coeff e f ∈ I ^ (n - e.degree)) :
    f ∈ (Ideal.map C I ⊔ Ideal.span (Set.range X)) ^ n := by
  classical
  have := Fintype.ofFinite ι
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [splitConstant f]
    refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun k _ => ?_)
    · have h0 := hf 0
      rw [map_zero, tsub_zero] at h0
      have h1 : C (coeff 0 f) ∈ Ideal.map (C : R →+* MvPowerSeries ι R) (I ^ (n + 1)) :=
        Ideal.mem_map_of_mem _ h0
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_right_mono le_sup_left _ h1
    · rw [pow_succ']
      refine Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)) (ih _ fun e => ?_)
      rw [coeff_coordinateQuotient]
      split_ifs
      · have h2 := hf (e + single k 1)
        rw [map_add (f := _), degree_single] at h2
        have h3 : n + 1 - (e.degree + 1) = n - e.degree := by omega
        rwa [h3] at h2
      · exact Ideal.zero_mem _


/-- For finitely many variables the mixed jet ideal is contained in the
corresponding power of the ideal generated by p and the coordinates. -/
theorem mixedJet_le_pow [Finite ι] (p n : ℕ) : jetIdeal (ι := ι) (Ideal.span {(p : R)}) n ≤
    (Ideal.span {(p : MvPowerSeries ι R)} ⊔ Ideal.span (Set.range X)) ^ n := by
  intro f hf
  have mem := mem_pow_of_coeff (Ideal.span {(p : R)}) n f hf
  simpa only [Ideal.map_span,Set.image_singleton,map_natCast] using mem

/-- If p and the variables land in the same square-zero ideal, the
second mixed jet suffices to evaluate every series. -/
theorem kills_second_jet [Finite ι] {B : Type} [CommRing B] (p : ℕ)
    (q : MvPowerSeries ι R →+* B) (J : Ideal B) (sq : J ^ 2 = ⊥)
    (hp : (p : B) ∈ J) (vars : ∀ i, q (X i) ∈ J) :
    ∀ F ∈ jetIdeal (Ideal.span {(p : R)}) 2, q F = 0 := by
  let N : Ideal (MvPowerSeries ι R) := Ideal.span {(p : MvPowerSeries ι R)} ⊔ Ideal.span (Set.range X)
  have inc : N ≤ J.comap q := by
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ rfl
      simpa [Ideal.mem_comap] using hp
    · rintro _ ⟨i,rfl⟩
      exact vars i
  have mapped : Ideal.map q (N ^ 2) ≤ ⊥ := by
    rw [Ideal.map_pow,← sq]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr inc) _
  intro F hF
  exact mapped (Ideal.mem_map_of_mem q (mixedJet_le_pow p 2 hF))

/-- Sending each variable to an element topologically nilpotent for the
p-adic topology suffices for continuity on all the mixed jets. -/
theorem mixedJet_continuous [Finite ι] {B : Type} [CommRing B] (p : ℕ) (q : MvPowerSeries ι R →+* B)
    (h : ∀ i : ι, q (X i) ∈ (Ideal.span {(p : B)}).radical) (n : ℕ) :
    ∃ m : ℕ, jetIdeal (Ideal.span {(p : R)}) m ≤ ((Ideal.span {(p : B)}) ^ n).comap q := by
  classical
  let J : Ideal (MvPowerSeries ι R) := Ideal.span {(p : MvPowerSeries ι R)} ⊔ Ideal.span (Set.range X)
  let I : Ideal B := Ideal.span {(p : B)}
  have contained : J.map q ≤ I.radical := by
    rw [Ideal.map_le_iff_le_comap]
    apply sup_le
    · rw [Ideal.span_le,Set.singleton_subset_iff,SetLike.mem_coe,Ideal.mem_comap,map_natCast]
      exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
  have finite : J.FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span (Set.finite_range _))
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg contained (finite.map _)
  refine ⟨m*n,(mixedJet_le_pow p _).trans ?_⟩
  rw [Ideal.map_le_iff_le_comap.symm,Ideal.map_pow,pow_mul]
  exact Ideal.pow_right_mono hm n

/-- At topologically nilpotent coordinates, an integral evaluation is the
convergent sum of its evaluated monomials in the chosen p-adic field. -/
theorem hasSum_of_integralEvaluation [Finite ι] {p : ℕ} [Fact p.Prime]
    (q : MvPowerSeries ι R →+* valRingCp p)
    (small : ∀ i, q (X i) ∈ (Ideal.span {(p : valRingCp p)}).radical) (F : MvPowerSeries ι R) :
    HasSum (fun d : ι →₀ ℕ ↦ (q (C (coeff d F)) : ℂ_[p]) *
      d.prod (fun i a ↦ (q (X i) : ℂ_[p]) ^ a)) (q F : ℂ_[p]) := by
  classical
  let Q := (valRingCp p).subtype.comp q
  have term (d : ι →₀ ℕ) : Q (monomial d (coeff d F)) =
      (q (C (coeff d F)) : ℂ_[p]) * d.prod (fun i a ↦ (q (X i) : ℂ_[p]) ^ a) := by
    rw [monomial_eq',map_mul,map_finsuppProd]
    simp only [map_pow]
    rfl
  simp_rw [← term]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (New.norm_p_lt_one (p := p) (F := ℂ_[p]))
  obtain ⟨m, hm⟩ := mixedJet_continuous p q small n
  refine ⟨(Finsupp.finite_of_degree_lt (σ := ι) m).toFinset, ?_⟩
  intro s hs
  let tail := (∑ d ∈ s, monomial d (coeff d F)) - F
  have mem : tail ∈ jetIdeal (Ideal.span {(p : R)}) m := by
    intro e
    by_cases h : e.degree < m
    · have he : e ∈ s := hs ((Set.Finite.mem_toFinset _).mpr h)
      simp [tail, coeff_monomial, he]
    · simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  have qt : q tail ∈ (Ideal.span {(p : valRingCp p)}) ^ n := hm mem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, valRingCp.dvd_iff_norm_le] at qt
  rw [dist_eq_norm, ← map_sum, show (q F : ℂ_[p]) = Q F from rfl, ← map_sub]
  exact lt_of_le_of_lt (show ‖Q tail‖ ≤ ‖(p : ℂ_[p])‖ ^ n by simpa [Q] using qt) hn

/-- If a multiplicative character series takes a nontrivial value at a
formal point, one of its nonconstant monomials attains at least the norm
of that value minus one. This also applies at residue characteristic two. -/
theorem exists_detecting_monomial {p : ℕ} [Fact p.Prime] {ι : Type}
    (G : MvPowerSeries ι (valRingCp p)) (e : MvPowerSeries ι (valRingCp p) →ₐ[valRingCp p] valRingCp p)
    (one : constantCoeff G = 1) (detected : (e G : ℂ_[p]) ≠ 1)
    (sums : ∀ H : MvPowerSeries ι (valRingCp p), HasSum (fun d : ι →₀ ℕ ↦ ((coeff d H : valRingCp p) : ℂ_[p]) *
      d.prod (fun i n ↦ (e (X i) : ℂ_[p]) ^ n)) (e H : ℂ_[p])) :
    ∃ d : ι →₀ ℕ, d ≠ 0 ∧ ‖(e G : ℂ_[p]) - 1‖ ≤
      ‖((coeff d G : valRingCp p) : ℂ_[p]) * d.prod (fun i n ↦ (e (X i) : ℂ_[p]) ^ n)‖ := by
  classical
  let term (d : ι →₀ ℕ) := ((coeff d (G-1) : valRingCp p) : ℂ_[p]) * d.prod (fun i n ↦ (e (X i) : ℂ_[p]) ^ n)
  let v := (e G : ℂ_[p]) - 1
  have pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr detected)
  have sum : HasSum term v := by
    have h : HasSum term (e (G - 1) : ℂ_[p]) := sums (G - 1)
    rw [map_sub,map_one] at h
    exact h
  have nonzero : ∃ d, ‖v‖ ≤ ‖term d‖ := by
    by_contra! small
    have mem : v ∈ Metric.ball 0 ‖v‖ :=
      (IsUltrametricDist.isClosed_ball 0 ‖v‖).mem_of_tendsto sum (Filter.Eventually.of_forall fun s ↦ by
        rw [Metric.mem_ball,dist_zero_right]
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simpa using pos
        · obtain ⟨d,_,bound⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs term
          exact bound.trans_lt (small d))
    simp at mem
  obtain ⟨d,hd⟩ := nonzero
  have nz : d ≠ 0 := by
    intro eq
    subst d
    have h0 : term 0 = 0 := by simp [term, coeff_zero_eq_constantCoeff_apply,one]
    rw [h0,norm_zero] at hd
    exact pos.not_ge hd
  refine ⟨d,nz,?_⟩
  simpa [term,map_sub,coeff_one,nz] using hd

/-- If every parameter maps to zero, specialization reads only the constant
coefficient. The target ring and the coefficient map are arbitrary. -/
theorem apply_eq_constant_of_variables_zero [Fintype ι] {B : Type} [CommRing B]
    (q : MvPowerSeries ι R →+* B) (h : ∀ i, q (X i) = 0) (F : MvPowerSeries ι R) :
    q F = q (C (constantCoeff F)) := by
  classical
  conv_lhs => rw [splitConstant F]
  simp [h,coeff_zero_eq_constantCoeff_apply]

end Jets

/-- Extend the coefficients of the marked chart along the given valuation-ring map. -/
def chartCoefficientMap {O D ι : Type} [CommRing O] [CommRing D] [Algebra O D] : MvPowerSeries ι O →ₐ[O] MvPowerSeries ι D :=
  ⟨map (algebraMap O D),fun r ↦ by
    change map (algebraMap O D) (C r) = _
    rw [map_C,IsScalarTower.algebraMap_apply O D (MvPowerSeries ι D),← c_eq_algebraMap]⟩

section Character

variable {K : Type} [Field K] {O : ValuationSubring K} {S : Type} [CommRing S]
    {A : Over (Spec (CommRingCat.of O))} [AddObj A] [ModuleObj S A]
    {p : ℕ} {Ψ : AddChar (specOver O K ⟶ A) K} (T : CartierTorsionTower (S := S) O A p Ψ)
    {D ι : Type} [CommRing D] [Algebra O D]

/-- Specialization of the variables at zero over an extension of the coefficient ring. -/
def chartOrigin : MvPowerSeries ι D →ₐ[O] D :=
  ⟨constantCoeff, fun r ↦ by
    rw [IsScalarTower.algebraMap_apply O D (MvPowerSeries ι D),← c_eq_algebraMap]
    exact constantCoeff_C _⟩

private theorem value_congr {C : Type} [CommRing C] [Algebra O C] {x y : specOver O C ⟶ A}
    (e : x = y) {hx : ∃ n : ℕ, p ^ n • x = 0} {hy : ∃ n : ℕ, p ^ n • y = 0} :
    T.value x hx = T.value y hy := by subst y; rfl

/-- Specializing the formal point to a mixed jet gives a finite torsion point. -/
theorem torsion_on_mixedJet {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    (Y : specOver O (MvPowerSeries ι D) ⟶ A)
    (hY : specOver.map (chartOrigin (O := O)) ≫ Y = 0) (n : ℕ) :
    ∃ k : ℕ, p ^ k • (specOver.map (Ideal.Quotient.mkₐ O (jetIdeal (Ideal.span {(p : D)}) n)) ≫ Y) = 0 := by
  let I : Ideal D := Ideal.span {(p : D)}
  let P := MvPowerSeries ι D
  let J : Ideal P := jetIdeal I 1
  let Q := P ⧸ jetIdeal I n
  let π : P →ₐ[O] Q := Ideal.Quotient.mkₐ O _
  let N : Ideal Q := J.map π.toRingHom
  have nil : IsNilpotent N := by
    refine ⟨n,?_⟩
    change (Ideal.map (Ideal.Quotient.mk (jetIdeal I n)) J) ^ n = ⊥
    rw [← Ideal.map_pow,← le_bot_iff,← Ideal.map_quotient_self (jetIdeal I n)]
    exact Ideal.map_mono (jetIdeal_pow_le I n)
  have hp : (p : Q) ^ n = 0 := by
    change π ((p : P) ^ n) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply jetIdeal_pow_le I n
    apply Ideal.pow_mem_pow _ n
    apply jetIdeal_one_mem
    rw [map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  let r : Q →ₐ[O] Q ⧸ N := Ideal.Quotient.mkₐ O _
  let constants : D →ₐ[O] P := ⟨C,fun x ↦ by rw [IsScalarTower.algebraMap_apply O D P]; rfl⟩
  let b := (r.comp π).comp constants
  have factor : r.comp π = b.comp (chartOrigin (O := O)) := by
    ext1 F
    change Ideal.Quotient.mk N (π F) = Ideal.Quotient.mk N (π (C (constantCoeff F)))
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact Ideal.mem_map_of_mem π.toRingHom (jetIdeal_one_mem I (by simp))
  apply exists_pow_kills_formalPoint dim hp N nil
  rw [← Category.assoc,specOver.map_comp,factor,← specOver.map_comp,Category.assoc,hY,comp_zero]

/-- The unique integral series whose reductions read the Cartier tower on
the specified formal point. The coefficient ring can be any p-adically
complete extension of the valuation ring of the tower. -/
theorem existsUnique_characterSeries [IsAdicComplete (Ideal.span {(p : D)}) D] {g : ℕ}
    (dim : SmoothOfRelativeDimension g A.hom) (Y : specOver O (MvPowerSeries ι D) ⟶ A)
    (hY : specOver.map (chartOrigin (O := O)) ≫ Y = 0) :
    ∃! F : MvPowerSeries ι D, ∀ n : ℕ,
      let π := Ideal.Quotient.mkₐ O (jetIdeal (ι := ι) (Ideal.span {(p : D)}) n)
      π F = T.value (specOver.map π ≫ Y) (torsion_on_mixedJet dim Y hY n) := by
  apply existsUnique_series_of_mixedJets
  intro m n h
  let I : Ideal D := Ideal.span {(p : D)}
  let π := Ideal.Quotient.mkₐ O (jetIdeal (ι := ι) I n)
  let f := Ideal.Quotient.factorₐ O (jetIdeal_antitone (ι := ι) I h)
  have eq : specOver.map f ≫ (specOver.map π ≫ Y) =
      specOver.map (Ideal.Quotient.mkₐ O (jetIdeal (ι := ι) I m)) ≫ Y := by
    rw [← Category.assoc,specOver.map_comp]
    rfl
  refine (T.map_value (torsion_on_mixedJet dim Y hY n) f).trans ?_
  apply value_congr T eq

/-- Every evaluation killing a sufficiently deep mixed jet reads the finite
Cartier character at the image of the formal point. -/
def RepresentsCharacterSeries (Y : specOver O (MvPowerSeries ι D) ⟶ A) (F : MvPowerSeries ι D) : Prop :=
  ∀ (C : Type) [CommRing C] [Algebra O C] (q : MvPowerSeries ι D →ₐ[O] C),
    (∃ n : ℕ, jetIdeal (Ideal.span {(p : D)}) n ≤ RingHom.ker q.toRingHom) →
    ∃ h : ∃ k : ℕ, p ^ k • (specOver.map q ≫ Y) = 0, q F = T.value (specOver.map q ≫ Y) h

private theorem represents_of_jets {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom)
    {Y : specOver O (MvPowerSeries ι D) ⟶ A} (hY : specOver.map (chartOrigin (O := O)) ≫ Y = 0)
    {F : MvPowerSeries ι D} (hF : ∀ n : ℕ,
      let π := Ideal.Quotient.mkₐ O (jetIdeal (ι := ι) (Ideal.span {(p : D)}) n)
      π F = T.value (specOver.map π ≫ Y) (torsion_on_mixedJet dim Y hY n)) :
    T.RepresentsCharacterSeries Y F := by
  rintro C _ _ q ⟨n,hn⟩
  let J := jetIdeal (ι := ι) (Ideal.span {(p : D)}) n
  let π := Ideal.Quotient.mkₐ O J
  let f := Ideal.Quotient.liftₐ J q fun _ hx ↦ hn hx
  have e : specOver.map f ≫ (specOver.map π ≫ Y) = specOver.map q ≫ Y := by
    rw [← Category.assoc,specOver.map_comp]
    rfl
  obtain ⟨k,hk⟩ := torsion_on_mixedJet dim Y hY n
  refine ⟨⟨k,?_⟩,?_⟩
  · rw [← e,← comp_nsmul,hk,comp_zero]
  exact (congrArg f (hF n)).trans ((T.map_value (torsion_on_mixedJet dim Y hY n) f).trans
    (value_congr T e))

private theorem constantCoeff_eq_one [IsAdicComplete (Ideal.span {(p : D)}) D] {g : ℕ}
    (dim : SmoothOfRelativeDimension g A.hom)
    {Y : specOver O (MvPowerSeries ι D) ⟶ A} (hY : specOver.map (chartOrigin (O := O)) ≫ Y = 0)
    {F : MvPowerSeries ι D} (hF : T.RepresentsCharacterSeries Y F) : constantCoeff F = 1 := by
  let I : Ideal D := Ideal.span {(p : D)}
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  let π := Ideal.Quotient.mkₐ O (I ^ n)
  let q := π.comp (chartOrigin (O := O) (ι := ι))
  have eq : specOver.map q ≫ Y = 0 := by
    rw [show q = π.comp (chartOrigin (O := O)) from rfl,← specOver.map_comp,Category.assoc,hY,comp_zero]
  have hp : (p : D ⧸ I ^ n) ^ n = 0 := by
    change Ideal.Quotient.mk (I ^ n) ((p : D) ^ n) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n
  have std : T.value (0 : specOver O (D ⧸ I ^ n) ⟶ A) ⟨0,smul_zero _⟩ = 1 :=
    (T.formalCharacter dim hp ⊥ ⟨1,by simp⟩).map_zero_eq_one
  have bounded : jetIdeal (ι := ι) I n ≤ RingHom.ker q.toRingHom := by
    intro f hf
    change Ideal.Quotient.mk (I ^ n) (constantCoeff f) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [map_zero,Nat.sub_zero,coeff_zero_eq_constantCoeff_apply] using hf 0
  obtain ⟨_,read⟩ := hF _ q ⟨n,bounded⟩
  have one := read.trans ((value_congr T eq).trans std)
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
  apply Ideal.Quotient.eq.mp
  exact one.trans (map_one (Ideal.Quotient.mk (I ^ n))).symm

/-- The detecting character has one normalized power series on any
p-adically complete coefficient extension of the centred formal chart. -/
theorem existsUnique_representingCharacter [IsAdicComplete (Ideal.span {(p : D)}) D] {g : ℕ}
    (dim : SmoothOfRelativeDimension g A.hom) (Y : specOver O (MvPowerSeries ι D) ⟶ A)
    (hY : specOver.map (chartOrigin (O := O)) ≫ Y = 0) :
    ∃! F : MvPowerSeries ι D, constantCoeff F = 1 ∧ T.RepresentsCharacterSeries Y F := by
  obtain ⟨F,reads,unique⟩ := T.existsUnique_characterSeries dim Y hY
  have rep := T.represents_of_jets dim hY reads
  refine ⟨F,⟨T.constantCoeff_eq_one dim hY rep,rep⟩,fun G hG ↦ unique G fun n ↦ ?_⟩
  let π := Ideal.Quotient.mkₐ O (jetIdeal (ι := ι) (Ideal.span {(p : D)}) n)
  exact (hG.2 _ π ⟨n,fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩).choose_spec

/-- The representing series on a chosen centred point over the original
valuation ring, after extension to complete coefficients. -/
theorem existsUnique_characterSeries_on_chart [IsAdicComplete (Ideal.span {(p : D)}) D] {g : ℕ}
    (dim : SmoothOfRelativeDimension g A.hom) (Y : specOver O (MvPowerSeries ι O) ⟶ A)
    (hY : specOver.map (chartOrigin (O := O) (D := O)) ≫ Y = 0) :
    ∃! F : MvPowerSeries ι D, constantCoeff F = 1 ∧
      T.RepresentsCharacterSeries (specOver.map (chartCoefficientMap (D := D)) ≫ Y) F := by
  have comp : (chartOrigin (O := O) (ι := ι) (D := D)).comp chartCoefficientMap =
      (Algebra.ofId O D).comp (chartOrigin (D := O)) := by
    ext1 F
    exact constantCoeff_map _ _
  apply T.existsUnique_representingCharacter dim
  rw [← Category.assoc,specOver.map_comp,comp,← specOver.map_comp,Category.assoc,hY,comp_zero]

/-- Evaluation on a finite-level kernel point in a separated test algebra.
Continuity is expressed solely on the mixed jets and the powers of p.
The coefficient algebra may have torsion. -/
theorem RepresentsCharacterSeries.eval_of_level {Y : specOver O (MvPowerSeries ι D) ⟶ A}
    {F : MvPowerSeries ι D} (hF : T.RepresentsCharacterSeries Y F)
    {B : Type} [CommRing B] [Algebra O B] [IsHausdorff (Ideal.span {(p : B)}) B]
    (q : MvPowerSeries ι D →ₐ[O] B)
    (continuous : ∀ n : ℕ, ∃ m : ℕ, jetIdeal (Ideal.span {(p : D)}) m ≤
      (Ideal.span {(p : B)} ^ n).comap q.toRingHom)
    {k : ℕ} (f : T.ring k →ₐ[O] B) (hf : specOver.map f ≫ T.inclusion k = specOver.map q ≫ Y) :
    q F = f (T.character k) := by
  let I : Ideal B := Ideal.span {(p : B)}
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  let π := Ideal.Quotient.mkₐ O (I ^ n)
  obtain ⟨m,hm⟩ := continuous n
  have bounded : jetIdeal (ι := ι) (Ideal.span {(p : D)}) m ≤ RingHom.ker (π.comp q).toRingHom :=
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hm hx)
  obtain ⟨h,read⟩ := hF _ (π.comp q) ⟨m,bounded⟩
  have fac : specOver.map (π.comp f) ≫ T.inclusion k = specOver.map (π.comp q) ≫ Y := by
    rw [← specOver.map_comp,← specOver.map_comp,Category.assoc,Category.assoc,hf]
  have kill : p ^ k • (specOver.map (π.comp q) ≫ Y) = 0 := by
    have ann : (p ^ k : ℕ) • T.inclusion k = 0 := by
      rw [← Nat.cast_smul_eq_nsmul S,Nat.cast_pow]
      simpa using (T.kernel k).comp_eq_zero
    rw [← fac,← comp_nsmul,ann,comp_zero]
  rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
  apply Ideal.Quotient.eq.mp
  exact read.trans ((T.value_eq_at kill).trans (T.valueAt_of_factor kill (π.comp f) fac))

/-- A character series is multiplicative for the actual addition of formal
points. Its factors and product are compared at the same finite tests. -/
theorem RepresentsCharacterSeries.add {Y Z : specOver O (MvPowerSeries ι D) ⟶ A}
    {F G : MvPowerSeries ι D} (hF : T.RepresentsCharacterSeries Y F)
    (hG : T.RepresentsCharacterSeries Z G) : T.RepresentsCharacterSeries (Y+Z) (F*G) := by
  intro C _ _ q bounded
  obtain ⟨hy,ey⟩ := hF C q bounded
  obtain ⟨hz,ez⟩ := hG C q bounded
  obtain ⟨hk,hv⟩ := T.value_add hy hz
  have add := comp_add (specOver.map q) Y Z
  refine ⟨add.symm ▸ hk,?_⟩
  rw [map_mul,ey,ez,← hv]
  exact value_congr T add.symm

/-- The level comparison with the continuity check reduced to individual
coordinates, also for nondiscrete valuation rings. -/
theorem RepresentsCharacterSeries.eval_of_nilpotent_coordinates [Finite ι]
    {Y : specOver O (MvPowerSeries ι D) ⟶ A} {F : MvPowerSeries ι D}
    (hF : T.RepresentsCharacterSeries Y F)
    {B : Type} [CommRing B] [Algebra O B] [IsHausdorff (Ideal.span {(p : B)}) B]
    (q : MvPowerSeries ι D →ₐ[O] B)
    (hq : ∀ i, q (X i) ∈ (Ideal.span {(p : B)}).radical)
    {k : ℕ} (f : T.ring k →ₐ[O] B) (hf : specOver.map f ≫ T.inclusion k = specOver.map q ≫ Y) :
    q F = f (T.character k) :=
  hF.eval_of_level T q (mixedJet_continuous p q.toRingHom hq) f hf

end Character

end New.Raynaud.CartierTorsionTower
