import Mathlib

noncomputable section
namespace LocalTau
open IsDedekindDomain HeightOneSpectrum Matrix
open scoped Polynomial WithZero Topology
abbrev k := ZMod 2
abbrev F := RatFunc k
local instance decF : DecidableEq F := Classical.decEq _
abbrev Ainf := (RatFunc.inftyValuation k).valuationSubring.toSubring
abbrev Afin := FunctionField.ringOfIntegers k F

local instance dvr : IsDiscreteValuationRing Ainf :=
  inferInstanceAs (IsDiscreteValuationRing (RatFunc.inftyValuation k).valuationSubring)
local instance frac : IsFractionRing Ainf F :=
  inferInstanceAs (IsFractionRing (RatFunc.inftyValuation k).valuationSubring F)

abbrev FinP := HeightOneSpectrum Afin
abbrev InfP := HeightOneSpectrum Ainf
def polyEquiv : Afin ≃ₐ[k[X]] k[X] := IsIntegralClosure.equiv k[X] Afin F k[X]
def atZero : Afin →+* k := (Polynomial.evalRingHom 0).comp polyEquiv.toRingEquiv.toRingHom
def v0 : FinP where
  asIdeal := RingHom.ker atZero
  isPrime := RingHom.ker_isPrime _
  ne_bot := by
    intro h
    have hx : polyEquiv.symm Polynomial.X ∈ RingHom.ker atZero := by
      simp [RingHom.mem_ker, atZero]
    rw [h, Ideal.mem_bot] at hx
    exact (Polynomial.X_ne_zero (R := k)) (by simpa using congrArg polyEquiv hx)
def wInf : InfP := IsDiscreteValuationRing.maximalIdeal Ainf

theorem binary : ∀ x : k, x = 0 ∨ x = 1 := by decide

theorem binary_ker {R : Type} [CommRing R] (f : R →+* k) (a : R) :
    a ∈ RingHom.ker f ∨ a - 1 ∈ RingHom.ker f := by
  rw [RingHom.mem_ker, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  exact binary _

theorem v0_binary (x : Afin) : x ∈ v0.asIdeal ∨ x - 1 ∈ v0.asIdeal := binary_ker atZero x

theorem infty_sub_one (x : F) (hx : RatFunc.inftyValuation k x = 1) :
    RatFunc.inftyValuation k (x - 1) < 1 := by
  have hn : x ≠ 0 := by intro e; rw [e, map_zero] at hx; exact zero_ne_one hx
  have hnum := RatFunc.num_ne_zero hn
  have hden := RatFunc.denom_ne_zero x
  have hd : x.num.natDegree = x.denom.natDegree := by
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero k hn,
      ← WithZero.exp_zero, WithZero.exp_inj, RatFunc.intDegree] at hx
    omega
  have hl : x.num.leadingCoeff = x.denom.leadingCoeff := by
    exact ((binary _).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hnum)).trans
      ((binary _).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hden)).symm
  have hlt := Polynomial.degree_sub_lt_left
    (show x.num.degree = x.denom.degree by
      rw [Polynomial.degree_eq_natDegree hnum, Polynomial.degree_eq_natDegree hden, hd]) hnum hl
  have he : x - 1 = (algebraMap k[X] F (x.num - x.denom)) /
      (algebraMap k[X] F x.denom) := by
    rw [map_sub, sub_div, RatFunc.num_div_denom, div_self (RatFunc.algebraMap_ne_zero hden)]
  rw [he, map_div₀]
  by_cases heq : x.num - x.denom = 0
  · simp [heq]
  have hnat := Polynomial.natDegree_lt_natDegree heq hlt
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k heq,
    RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial k hden,
    ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem wInf_binary (x : Ainf) : x ∈ wInf.asIdeal ∨ x - 1 ∈ wInf.asIdeal := by
  have hm (a : Ainf) : a ∈ wInf.asIdeal ↔ RatFunc.inftyValuation k a.1 < 1 :=
    Valuation.mem_maximalIdeal_iff F (RatFunc.inftyValuation k) (a := a)
  rw [hm, hm]
  exact (lt_or_eq_of_le (show RatFunc.inftyValuation k x.1 ≤ 1 from x.2)).imp_right
    (infty_sub_one _)

section Residue
variable {R : Type} [CommRing R] [IsDedekindDomain R]
  (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] (v : HeightOneSpectrum R)

theorem approx_integer (x : v.adicCompletionIntegers L) :
    ∃ a : R, Valued.v ((algebraMap R (v.adicCompletionIntegers L) a).1 - x.1) < 1 := by
  have hn : {y : v.adicCompletion L | Valued.v (y - x.1) < 1} ∈ 𝓝 x.1 :=
    Valued.mem_nhds.mpr ⟨1, fun _ hy => (Valuation.restrict_lt_one_iff _).mp hy⟩
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap L).mem_nhds hn
  change Valued.v ((y : v.adicCompletion L) - x.1) < 1 at hy
  have hy' : v.valuation L y ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation' v]
    exact (sub_add_cancel (y : v.adicCompletion L) x.1) ▸
      (Valued.v.map_add _ _).trans (max_le hy.le (show Valued.v x.1 ≤ 1 from x.2))
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy' 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v ((algebraMap R (v.adicCompletionIntegers L) a).1 -
      (y : v.adicCompletion L)) < 1 := by
    change Valued.v (algebraMap L (v.adicCompletion L) (algebraMap R L a) -
      algebraMap L (v.adicCompletion L) y) < 1
    rw [← map_sub]
    exact (valuedAdicCompletion_eq_valuation' v _).trans_lt ha
  exact (sub_add_sub_cancel _ (y : v.adicCompletion L) x.1) ▸
    (Valued.v.map_add _ _).trans_lt (max_lt ha' hy)

open IsLocalRing in
theorem residue_binary (hv : ∀ a : R, a ∈ v.asIdeal ∨ a - 1 ∈ v.asIdeal)
    (t : ResidueField (v.adicCompletionIntegers L)) : t = 0 ∨ t = 1 := by
  obtain ⟨x, rfl⟩ := residue_surjective t
  let f := algebraMap R (v.adicCompletionIntegers L)
  obtain ⟨a, ha⟩ := approx_integer L v x
  have he : residue _ (f a) = residue _ x :=
    sub_eq_zero.mp (by
      rw [← map_sub, residue_eq_zero_iff]
      exact (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr ha)
  have hz (b : R) (hb : b ∈ v.asIdeal) : residue _ (f b) = 0 := by
    rw [residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff _ Valued.v).mpr
    exact (valuedAdicCompletion_eq_valuation' v _).trans_lt
      ((v.valuation_lt_one_iff_mem b (K := L)).mpr hb)
  rw [← he]
  rcases hv a with h | h
  · exact Or.inl (hz _ h)
  · right
    simpa [map_sub, sub_eq_zero] using hz _ h

def binaryEquiv (M : Type) [Field M] (h : ∀ x : M, x = 0 ∨ x = 1) : M ≃+* k := by
  classical
  have he : (Set.univ : Set M) = {0, 1} := by ext x; simp [h x]
  haveI : Finite M := Set.finite_univ_iff.mp (by rw [he]; exact Set.toFinite _)
  letI : Fintype M := Fintype.ofFinite M
  exact (ZMod.ringEquivOfPrime M Nat.prime_two (by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, he, Set.ncard_pair zero_ne_one])).symm

def resEquiv (hv : ∀ a : R, a ∈ v.asIdeal ∨ a - 1 ∈ v.asIdeal) :
    IsLocalRing.ResidueField (v.adicCompletionIntegers L) ≃+* k :=
  binaryEquiv _ (residue_binary L v hv)
end Residue

def residue0 := resEquiv F v0 v0_binary
def residueInf := resEquiv F wInf wInf_binary

abbrev GL₂ (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R
abbrev Vec := Fin 2 → k
abbrev Pts := {v : Vec // v ≠ 0}

def perm : GL₂ k →* Equiv.Perm Pts where
  toFun g := Equiv.Perm.subtypePerm (GeneralLinearGroup.toLin g).toLinearEquiv.toEquiv
    (p := fun v => v ≠ 0) (fun v => not_congr ((GeneralLinearGroup.toLin g).toLinearEquiv.map_eq_zero_iff))
  map_one' := by
    ext x : 1
    apply Subtype.ext
    exact Matrix.one_mulVec x.1
  map_mul' g h := by
    ext x : 1
    apply Subtype.ext
    exact (Matrix.mulVec_mulVec _ g.val h.val).symm

def castSign : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom
def sgnGL2 : GL₂ k →* ℂˣ := castSign.comp (Equiv.Perm.sign.comp perm)
def upper : GL₂ k := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [det_fin_two])
def lower : GL₂ k := GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [det_fin_two])
def e₁ : Pts := ⟨![1, 0], by decide⟩
def e₂ : Pts := ⟨![0, 1], by decide⟩
def e₃ : Pts := ⟨![1, 1], by decide⟩

theorem pts_cases (x : Pts) : x = e₁ ∨ x = e₂ ∨ x = e₃ := by
  rcases binary (x.1 0) with h | h <;> rcases binary (x.1 1) with t | t
  · exact (x.2 (by funext i; fin_cases i <;> assumption)).elim
  · exact Or.inr (Or.inl (Subtype.ext (by funext i; fin_cases i <;> assumption)))
  · exact Or.inl (Subtype.ext (by funext i; fin_cases i <;> assumption))
  · exact Or.inr (Or.inr (Subtype.ext (by funext i; fin_cases i <;> assumption)))

theorem pts_card : Fintype.card Pts = 3 := by
  have h : (Finset.univ : Finset Pts) = {e₁,e₂,e₃} := by
    ext x
    simp [pts_cases x]
  rw [← Finset.card_univ, h]
  decide

theorem perm_upper : perm upper = Equiv.swap e₂ e₃ := by
  ext x : 1
  apply Subtype.ext
  change !![(1 : k), 1; 0, 1] *ᵥ x.1 = (Equiv.swap e₂ e₃ x).1
  rcases pts_cases x with rfl | rfl | rfl <;> decide

theorem perm_lower : perm lower = Equiv.swap e₁ e₃ := by
  ext x : 1
  apply Subtype.ext
  change !![(1 : k), 0; 1, 1] *ᵥ x.1 = (Equiv.swap e₁ e₃ x).1
  rcases pts_cases x with rfl | rfl | rfl <;> decide

theorem castSign_neg : castSign (-1) = -1 := by
  apply Units.ext
  change ((↑(-1 : ℤˣ) : ℤ) : ℂ) = -1
  simp

theorem sgn_upper : sgnGL2 upper = -1 := by
  change castSign (Equiv.Perm.sign (perm upper)) = _
  rw [perm_upper, Equiv.Perm.sign_swap (by decide), castSign_neg]
theorem sgn_lower : sgnGL2 lower = -1 := by
  change castSign (Equiv.Perm.sign (perm lower)) = _
  rw [perm_lower, Equiv.Perm.sign_swap (by decide), castSign_neg]
theorem sgn_one : sgnGL2 1 = 1 := map_one _

theorem sgn_cases (g : GL₂ k) : sgnGL2 g = 1 ∨ sgnGL2 g = -1 := by
  change castSign (Equiv.Perm.sign (perm g)) = _ ∨ castSign (Equiv.Perm.sign (perm g)) = _
  rcases Int.units_eq_one_or (Equiv.Perm.sign (perm g)) with h | h <;> simp [h, castSign_neg]
theorem sgn_range : Set.range sgnGL2 = {1, -1} := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact sgn_cases g
  · rintro (rfl | rfl)
    · exact ⟨1, sgn_one⟩
    · exact ⟨upper, sgn_upper⟩

def ptsEquiv : Pts ≃ Fin 3 := Fintype.equivFinOfCardEq pts_card

theorem perm_bijective : Function.Bijective perm := by
  classical
  let _ : Fintype (GL₂ k) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card perm).mpr
  constructor
  · intro a b h
    apply Units.ext
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    by_cases hv : v = 0
    · rw [hv, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact congrArg (fun σ : Equiv.Perm Pts => (σ ⟨v,hv⟩).1) h
  · rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field, Fintype.card_perm, pts_card]
    rw [show Fintype.card k = 2 from ZMod.card 2, Fin.prod_univ_two]
    decide

def S₃Equiv : GL₂ k ≃* Equiv.Perm (Fin 3) :=
  (MulEquiv.ofBijective perm perm_bijective).trans ptsEquiv.permCongrHom

theorem sgn_S₃ (g : GL₂ k) : sgnGL2 g = castSign (Equiv.Perm.sign (S₃Equiv g)) :=
  congrArg castSign (Equiv.Perm.sign_permCongr ptsEquiv (perm g)).symm

section Lift
variable {R : Type} [CommRing R] (O : Subring R)

theorem gl_injective : Function.Injective (GeneralLinearGroup.map (n := Fin 2) O.subtype) := by
  intro a b e
  exact GeneralLinearGroup.ext fun i j => Subtype.ext (congrArg (fun g : GL₂ R => g.val i j) e)

def integralEquiv : GL₂ O ≃* (GeneralLinearGroup.map (n := Fin 2) O.subtype).range :=
  MonoidHom.ofInjective (gl_injective O)

theorem integral_entry (x : (GeneralLinearGroup.map (n := Fin 2) O.subtype).range)
    (i j : Fin 2) : (((integralEquiv O).symm x).val i j).1 = x.1.val i j :=
  congrArg (fun g : GL₂ R => g.val i j) (MonoidHom.apply_ofInjective_symm (gl_injective O) x)

theorem integral_mem {x : GL₂ R} (hx : ∀ i j, x.val i j ∈ O)
    (hi : ∀ i j, x.inv i j ∈ O) : x ∈ (GeneralLinearGroup.map O.subtype).range := by
  let a : Matrix (Fin 2) (Fin 2) O := Matrix.of fun i j => ⟨_, hx i j⟩
  let b : Matrix (Fin 2) (Fin 2) O := Matrix.of fun i j => ⟨_, hi i j⟩
  have hm (p q : Matrix (Fin 2) (Fin 2) O)
      (h : p.map O.subtype * q.map O.subtype = 1) : p * q = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_one O.subtype (map_zero _) (map_one _)] at h
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun M => M i j) h)
  exact ⟨⟨a, b, hm a b x.val_inv, hm b a x.inv_val⟩, Units.ext rfl⟩

theorem center_binary (z : GL₂ k) (hz : z ∈ Subgroup.center (GL₂ k)) : z = 1 := by
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨c, rfl⟩ := hz
  have hc : c = 1 := Units.ext ((binary c.val).resolve_left (Units.ne_zero c))
  rw [hc, map_one]

theorem red_center_of_section {D : Type} [Group D] (H : Subgroup D) (r : H →* GL₂ k)
    (s : GL₂ k → H) (hs : ∀ a, r (s a) = a) (z : H) (hz : z.1 ∈ Subgroup.center D) :
    r z = 1 := by
  apply center_binary
  apply Subgroup.mem_center_iff.mpr
  intro a
  have h : s a * z = z * s a := Subtype.ext (Subgroup.mem_center_iff.mp hz (s a).1)
  simpa only [map_mul, hs] using congrArg r h
end Lift

abbrev A := IsDedekindDomain.FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)
def O_A : Subring A :=
  {/- 逐处取整 -/carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
   /- 乘法封闭 -/mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
   /- 乘法单位 -/one_mem' := ⟨fun _ => Subring.one_mem _, fun _ => Subring.one_mem _⟩
   /- 加法封闭 -/add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
   /- 加法单位 -/zero_mem' := ⟨fun _ => Subring.zero_mem _, fun _ => Subring.zero_mem _⟩
   /- 取负封闭 -/neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
abbrev G := Matrix.GeneralLinearGroup (Fin 2) A
def K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
def diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
def G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
def scalarGL : Aˣ →* G :=
  { toFun := fun z => Units.mk (Matrix.diagonal (fun _ : Fin 2 => (z : A))) (Matrix.diagonal (fun _ : Fin 2 => z.inv))
      (by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact z.val_inv)
      (by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; exact z.inv_val)
    map_one' := by apply Units.ext; exact Matrix.diagonal_one
    map_mul' := fun a b => by apply Units.ext; exact (Matrix.diagonal_mul_diagonal (fun _ : Fin 2 => (a : A)) (fun _ : Fin 2 => (b : A))).symm }
def U : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin 2, u.val i i = 1) ∧ (∀ i j : Fin 2, j < i → u.val i j = 0) }

def evFin (v : FinP) : A →+* v.adicCompletion F where
  toFun x := x.1 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def evInf (w : InfP) : A →+* w.adicCompletion F where
  toFun x := x.2 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def pr0 : O_A →+* v0.adicCompletionIntegers F :=
  ((evFin v0).comp O_A.subtype).codRestrict (v0.adicCompletionIntegers F).toSubring
    (fun x => x.2.1 v0)
def prInf : O_A →+* wInf.adicCompletionIntegers F :=
  ((evInf wInf).comp O_A.subtype).codRestrict (wInf.adicCompletionIntegers F).toSubring
    (fun x => x.2.2 wInf)
def ρ0 : O_A →+* k := residue0.toRingHom.comp ((IsLocalRing.residue _).comp pr0)
def ρInf : O_A →+* k := residueInf.toRingHom.comp ((IsLocalRing.residue _).comp prInf)
def liftK : K0 →* GL₂ O_A := (integralEquiv O_A).symm.toMonoidHom
def red0 : K0 →* GL₂ k := (GeneralLinearGroup.map ρ0).comp liftK
def redInf : K0 →* GL₂ k := (GeneralLinearGroup.map ρInf).comp liftK
def τ : K0 →* ℂˣ := (sgnGL2.comp red0) * (sgnGL2.comp redInf)
def K1 : Subgroup K0 := τ.ker
def K_open : Subgroup K0 := red0.ker ⊓ redInf.ker
def K1G : Subgroup G := K1.map K0.subtype

theorem τ_apply (x : K0) : τ x = sgnGL2 (red0 x) * sgnGL2 (redInf x) := rfl
theorem τ_cases (x : K0) : τ x = 1 ∨ τ x = -1 := by
  rw [τ_apply]
  rcases sgn_cases (red0 x) with h | h <;> rcases sgn_cases (redInf x) with t | t <;> simp [h,t]
theorem K_open_le : K_open ≤ K1 := by
  intro x hx
  change red0 x = 1 ∧ redInf x = 1 at hx
  change τ x = 1
  rw [τ_apply, hx.1, hx.2, sgn_one, mul_one]
theorem K1_index : K1.index ≤ 2 := by
  rw [K1, Subgroup.index_ker]
  change (Set.range τ).ncard ≤ 2
  have hn : (1 : ℂˣ) ≠ -1 := by
    intro h
    have := congrArg Units.val h
    norm_num at this
  refine le_trans ?_ (Set.ncard_pair hn).le
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨x, rfl⟩
  exact τ_cases x
theorem K_open_finite : K_open.FiniteIndex := by unfold K_open; infer_instance
theorem K1_finite : K1.FiniteIndex := by
  have := K_open_finite
  exact Subgroup.finiteIndex_of_le K_open_le
theorem K1G_le : K1G ≤ K0 := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2
theorem K1G_subgroupOf : K1G.subgroupOf K0 = K1 :=
  Subgroup.comap_map_eq_self_of_injective K0.subtype_injective _
theorem K1G_finite : (K1G.subgroupOf K0).FiniteIndex := K1G_subgroupOf.symm ▸ K1_finite

def constCoeff : k →+* O_A := (diagEmb.comp RatFunc.C).codRestrict O_A (by
  intro a
  rcases binary a with rfl | rfl
  · rw [map_zero]; exact O_A.zero_mem
  · rw [map_one]; exact O_A.one_mem)
def constK : GL₂ k →* K0 := (integralEquiv O_A).toMonoidHom.comp
  (GeneralLinearGroup.map constCoeff)
def constEmb : GL₂ k →* G := GeneralLinearGroup.map (diagEmb.comp RatFunc.C)
theorem constK_val (a : GL₂ k) : (constK a).1 = constEmb a := rfl
theorem liftK_const (a : GL₂ k) : liftK (constK a) = GeneralLinearGroup.map constCoeff a :=
  (integralEquiv O_A).symm_apply_apply _
theorem red_const (ρ : O_A →+* k) (a : GL₂ k) :
    GeneralLinearGroup.map ρ (liftK (constK a)) = a := by
  rw [liftK_const]
  apply GeneralLinearGroup.ext
  intro i j
  rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply]
  rcases binary (a.val i j) with h | h <;> rw [h] <;> simp
theorem red0_const (a : GL₂ k) : red0 (constK a) = a := red_const ρ0 a
theorem redInf_const (a : GL₂ k) : redInf (constK a) = a := red_const ρInf a
theorem τ_const (a : GL₂ k) : τ (constK a) = 1 := by
  rw [τ_apply, red0_const, redInf_const]
  rcases sgn_cases a with h | h <;> simp [h]
theorem red0_center (z : K0) (hz : z.1 ∈ Subgroup.center G) : red0 z = 1 :=
  red_center_of_section K0 red0 constK red0_const z hz
theorem redInf_center (z : K0) (hz : z.1 ∈ Subgroup.center G) : redInf z = 1 :=
  red_center_of_section K0 redInf constK redInf_const z hz

section Local
variable {R S : Type} [CommRing R] [CommRing S]

def up (x : R) : GL₂ R := GeneralLinearGroup.mk'' !![1, x; 0, 1]
  (by simp [Matrix.det_fin_two])
def lo (x : R) : GL₂ R := GeneralLinearGroup.mk'' !![1, 0; x, 1]
  (by simp [Matrix.det_fin_two])
def turn (R : Type) [CommRing R] : GL₂ R := GeneralLinearGroup.mk'' !![0, 1; 1, 0]
  (by simp [Matrix.det_fin_two])
theorem up_val (x : R) : (up x).val = !![1,x;0,1] := rfl
theorem lo_val (x : R) : (lo x).val = !![1,0;x,1] := rfl
theorem turn_val : (turn R).val = !![0,1;1,0] := rfl
theorem up_zero : up (0 : R) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [up_val, Units.val_one]
  fin_cases i <;> fin_cases j <;> simp
theorem map_up (f : R →+* S) (y : R) : GeneralLinearGroup.map f (up y) = up (f y) := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [GeneralLinearGroup.map_apply, up_val, up_val]
  fin_cases i <;> fin_cases j <;> simp
theorem map_lo (f : R →+* S) (y : R) : GeneralLinearGroup.map f (lo y) = lo (f y) := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [GeneralLinearGroup.map_apply, lo_val, lo_val]
  fin_cases i <;> fin_cases j <;> simp
theorem map_turn (f : R →+* S) : GeneralLinearGroup.map f (turn R) = turn S := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [GeneralLinearGroup.map_apply, turn_val, turn_val]
  fin_cases i <;> fin_cases j <;> simp

variable {L : Type} [Field L] (O : ValuationSubring L)

theorem triangularize_aux (g : GL₂ L) (hd : g.val 1 1 ≠ 0)
    (hm : g.val 1 0 / g.val 1 1 ∈ O) :
    ∃ b : GL₂ O, (g * GeneralLinearGroup.map O.subtype b).val 1 0 = 0 := by
  refine ⟨lo (-⟨_, hm⟩ : O), ?_⟩
  rw [map_lo, Units.val_mul, lo_val, Matrix.mul_apply, Fin.sum_univ_two]
  change g.val 1 0 * 1 + g.val 1 1 * (-(g.val 1 0 / g.val 1 1)) = 0
  rw [mul_one, mul_neg, mul_div_cancel₀ _ hd, add_neg_cancel]

theorem triangularize (g : GL₂ L) :
    ∃ b : GL₂ O, (g * GeneralLinearGroup.map O.subtype b).val 1 0 = 0 := by
  have hc : (g * turn L).val 1 0 = g.val 1 1 := by
    simp [Units.val_mul, turn_val, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : (g * turn L).val 1 1 = g.val 1 0 := by
    simp [Units.val_mul, turn_val, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases h : g.val 1 1 = 0
  · exact ⟨turn O, by rw [map_turn, hc, h]⟩
  rcases O.mem_or_inv_mem (g.val 1 0 / g.val 1 1) with hm | hm
  · exact triangularize_aux O g h hm
  by_cases h' : g.val 1 0 = 0
  · exact ⟨1, by rw [map_one, mul_one, h']⟩
  obtain ⟨b, hb⟩ := triangularize_aux O (g * turn L) (by rw [hd]; exact h') (by
    rw [hc, hd, ← inv_div]; exact hm)
  exact ⟨turn O * b, by rw [map_mul, map_turn, ← mul_assoc, hb]⟩

theorem upper_transport (g : GL₂ L) (hc : g.val 1 0 = 0) :
    ∃ y : L, g * up 1 = up y * g := by
  have hd : g.val 1 1 ≠ 0 := by
    intro he
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) L => M 1 1) g.val_inv
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc, he] at h
  refine ⟨g.val 0 0 / g.val 1 1, ?_⟩
  apply GeneralLinearGroup.ext
  intro i j
  rw [Units.val_mul, Units.val_mul, up_val, up_val]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc, div_mul_cancel₀ _ hd, add_comm]

theorem local_conjugate (g : GL₂ L) :
    ∃ (y : L) (b : GL₂ O), g⁻¹ * up y * g =
      GeneralLinearGroup.map O.subtype (b * up 1 * b⁻¹) := by
  obtain ⟨b, hb⟩ := triangularize O g
  obtain ⟨y, hy⟩ := upper_transport _ hb
  refine ⟨y, b, ?_⟩
  rw [map_mul, map_mul, map_inv, map_up, map_one]
  let t := GeneralLinearGroup.map O.subtype b
  calc
    _ = g⁻¹ * (up y * (g * t)) * t⁻¹ := by group
    _ = _ := by
      change g⁻¹ * (up y * (g * GeneralLinearGroup.map O.subtype b)) * _ = _
      rw [← hy]
      unfold t
      group
end Local

theorem τ_scalar_const (x : K0) (z : Aˣ) (a : GL₂ k)
    (h : x.1 = scalarGL z * constEmb a) : τ x = 1 := by
  let y := x * (constK a)⁻¹
  have hy : y.1 ∈ Subgroup.center G := by
    change x.1 * (constK a).1⁻¹ ∈ Subgroup.center G
    rw [constK_val, h, mul_inv_cancel_right, GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨z, rfl⟩
  have he : τ y = 1 := by rw [τ_apply, red0_center y hy, redInf_center y hy, sgn_one, mul_one]
  simpa only [y, map_mul, map_inv, τ_const, inv_one, mul_one] using he

theorem red_upper_aux (x : K0) (b : A) (h : x.1.val = !![1,b;0,1]) :
    ∃ a : O_A, a.1 = b ∧ liftK x = up a := by
  let a := (liftK x).val 0 1
  have ha : a.1 = b := (integral_entry O_A x 0 1).trans (by rw [h]; rfl)
  refine ⟨a, ha, gl_injective O_A ?_⟩
  rw [map_up]
  change GeneralLinearGroup.map O_A.subtype (liftK x) = up a.1
  rw [ha]
  exact (MonoidHom.apply_ofInjective_symm (gl_injective O_A) x).trans (Units.ext h)


theorem residue_zero {L : Type} [Field L] [Valued L ℤᵐ⁰]
    (e : IsLocalRing.ResidueField (Valued.v (R := L)).valuationSubring ≃+* k)
    (a : (Valued.v (R := L)).valuationSubring) :
    e (IsLocalRing.residue _ a) = 0 ↔ Valued.v a.1 < 1 := by
  rw [map_eq_zero_iff _ e.injective, IsLocalRing.residue_eq_zero_iff]
  exact Valuation.mem_maximalIdeal_iff _ _

theorem rho0_zero (a : O_A) : ρ0 a = 0 ↔ Valued.v (a.1.1 v0) < 1 :=
  residue_zero (L := v0.adicCompletion F) residue0 (pr0 a)
theorem rhoI_zero (a : O_A) : ρInf a = 0 ↔ Valued.v (a.1.2 wInf) < 1 :=
  residue_zero (L := wInf.adicCompletion F) residueInf (prInf a)

theorem sgn_up_one : sgnGL2 (up 1) = -1 := by
  rw [show up (1 : k) = upper from Units.ext rfl, sgn_upper]

theorem τ_up_lift (x : K0) (a : O_A) (ha : liftK x = up a)
    (hzero : ρ0 a = 1) (hinf : ρInf a = 0) : τ x = -1 := by
  rw [τ_apply]
  change sgnGL2 (GeneralLinearGroup.map ρ0 (liftK x)) *
    sgnGL2 (GeneralLinearGroup.map ρInf (liftK x)) = _
  rw [ha, map_up, map_up, hzero, hinf, up_zero, sgn_one, mul_one, sgn_up_one]

theorem τ_upper (x : K0) (b : A) (h : x.1.val = !![1,b;0,1])
    (h0 : Valued.v (b.1 v0) = 1) (hI : Valued.v (b.2 wInf) < 1) : τ x = -1 := by
  obtain ⟨a, he, ha⟩ := red_upper_aux x b h
  apply τ_up_lift x a ha
  · apply (binary _).resolve_left
    intro hz
    have ht := (rho0_zero a).mp hz
    rw [he] at ht
    exact (ne_of_lt ht) h0
  · apply (rhoI_zero a).mpr
    rw [he]
    exact hI

theorem map_gl_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : S →+* T) (p : R →+* S) (x : GL₂ R) :
    GeneralLinearGroup.map (f.comp p) x = GeneralLinearGroup.map f (GeneralLinearGroup.map p x) :=
  GeneralLinearGroup.ext fun _ _ => rfl

abbrev πFin (v : FinP) := GeneralLinearGroup.map (n := Fin 2) (evFin v)
abbrev πInf (w : InfP) := GeneralLinearGroup.map (n := Fin 2) (evInf w)
def r0 := residue0.toRingHom.comp (IsLocalRing.residue _)
def rI := residueInf.toRingHom.comp (IsLocalRing.residue _)

theorem red0_at (x : K0) (b : GL₂ (v0.adicCompletionIntegers F))
    (h : πFin v0 x.1 = GeneralLinearGroup.map (v0.adicCompletionIntegers F).subtype b) :
    red0 x = GeneralLinearGroup.map r0 b := by
  have e : GeneralLinearGroup.map pr0 (liftK x) = b := by
    apply gl_injective (v0.adicCompletionIntegers F).toSubring
    refine Eq.trans ?_ h
    exact GeneralLinearGroup.ext fun i j =>
      congrArg (evFin v0) (integral_entry O_A x i j)
  change GeneralLinearGroup.map (r0.comp pr0) (liftK x) = _
  rw [map_gl_comp, e]

theorem redInf_at (x : K0) (b : GL₂ (wInf.adicCompletionIntegers F))
    (h : πInf wInf x.1 = GeneralLinearGroup.map (wInf.adicCompletionIntegers F).subtype b) :
    redInf x = GeneralLinearGroup.map rI b := by
  have e : GeneralLinearGroup.map prInf (liftK x) = b := by
    apply gl_injective (wInf.adicCompletionIntegers F).toSubring
    refine Eq.trans ?_ h
    exact GeneralLinearGroup.ext fun i j =>
      congrArg (evInf wInf) (integral_entry O_A x i j)
  change GeneralLinearGroup.map (rI.comp prInf) (liftK x) = _
  rw [map_gl_comp, e]

theorem integral_of_projections (x : G)
    (hf : ∀ v, πFin v x ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range)
    (hi : ∀ w, πInf w x ∈ (GeneralLinearGroup.map (w.adicCompletionIntegers F).subtype).range) :
    x ∈ K0 := by
  have entry {L : Type} [Field L] (f : A →+* L) (O : ValuationSubring L) (z : G)
      (h : GeneralLinearGroup.map f z ∈ (GeneralLinearGroup.map O.subtype).range)
      (i j : Fin 2) : f (z.val i j) ∈ O := by
    obtain ⟨b, hb⟩ := h
    rw [← GeneralLinearGroup.map_apply, ← hb]
    exact (b.val i j).2
  apply integral_mem O_A
  · exact fun i j => ⟨fun v => entry (evFin v) _ x (hf v) i j,
      fun w => entry (evInf w) _ x (hi w) i j⟩
  · exact fun i j => ⟨fun v => entry (evFin v) _ x⁻¹ (by rw [map_inv]; exact Subgroup.inv_mem _ (hf v)) i j,
      fun w => entry (evInf w) _ x⁻¹ (by rw [map_inv]; exact Subgroup.inv_mem _ (hi w)) i j⟩

theorem supported_mem (v : FinP) (x : G)
    (h : πFin v x ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range)
    (hf : ∀ v' : FinP, v' ≠ v → πFin v' x = 1) (hi : ∀ w, πInf w x = 1) : x ∈ K0 := by
  apply integral_of_projections x
  · intro v'
    by_cases e : v' = v
    · subst v'; exact h
    rw [hf v' e]; exact Subgroup.one_mem _
  · intro w
    rw [hi]; exact Subgroup.one_mem _

theorem unramified (v : FinP) (hv : v ≠ v0)
    (ιv : GL₂ (v.adicCompletion F) →* G)
    (hι : ∀ (x : GL₂ (v.adicCompletion F)) (i j : Fin 2),
      ((ιv x).val i j).1 v = x.val i j ∧
      (∀ v' : FinP, v' ≠ v → ((ιv x).val i j).1 v' = if i = j then 1 else 0) ∧
      (∀ w : InfP, ((ιv x).val i j).2 w = if i = j then 1 else 0))
    (x : GL₂ (v.adicCompletion F))
    (hx : x ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range) :
    ιv x ∈ K1G := by
  have h : πFin v (ιv x) = x := GeneralLinearGroup.ext fun i j => (hι x i j).1
  have hf (v' : FinP) (e : v' ≠ v) : πFin v' (ιv x) = 1 := by
    apply GeneralLinearGroup.ext
    intro i j
    rw [Units.val_one, Matrix.one_apply]
    exact (hι x i j).2.1 v' e
  have hi (w : InfP) : πInf w (ιv x) = 1 := by
    apply GeneralLinearGroup.ext
    intro i j
    rw [Units.val_one, Matrix.one_apply]
    exact (hι x i j).2.2 w
  let y : K0 := ⟨ιv x, supported_mem v _ (by rw [h]; exact hx) hf hi⟩
  refine ⟨y, K_open_le ⟨?_, ?_⟩, rfl⟩
  · exact (red0_at y 1 (by rw [map_one]; exact hf _ hv.symm)).trans (map_one _)
  · exact (redInf_at y 1 (by rw [map_one]; exact hi _)).trans (map_one _)

section Cusp
def N₁ : Subgroup G := Subgroup.closure {u : G | (∀ i : Fin 2, u.val i i = 1) ∧
  (∀ i j : Fin 2, i ≠ j → ¬ (i.1 < 1 ∧ 1 ≤ j.1) → u.val i j = 0)}
def N₁F : Subgroup N₁ := G_F.comap N₁.subtype

theorem up_mem (y : A) : up y ∈ N₁ := by
  apply Subgroup.subset_closure
  change (∀ i : Fin 2, (up y).val i i = 1) ∧ _
  rw [up_val]
  constructor
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> simp

theorem up_mul {R : Type} [CommRing R] (x y : R) : up x * up y = up (x + y) := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [Units.val_mul, up_val, up_val, up_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem N₁_shape (x : N₁) : ∃ y : A, x.1 = up y := by
  let T : Subgroup G := {
    carrier := Set.range up
    one_mem' := ⟨0, up_zero⟩
    mul_mem' := by
      rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
      exact ⟨y + z, (up_mul y z).symm⟩
    inv_mem' := by
      rintro _ ⟨y, rfl⟩
      exact ⟨-y, eq_inv_of_mul_eq_one_left (by rw [up_mul, neg_add_cancel, up_zero])⟩ }
  have h : N₁ ≤ T := by
    apply (Subgroup.closure_le T).mpr
    rintro a ⟨ha, hb⟩
    refine ⟨a.val 0 1, GeneralLinearGroup.ext ?_⟩
    intro i j
    rw [up_val]
    fin_cases i <;> fin_cases j
    · exact (ha 0).symm
    · rfl
    · exact (hb 1 0 (by decide) (by decide)).symm
    · exact (ha 1).symm
  obtain ⟨y, hy⟩ := h x.2
  exact ⟨y, hy.symm⟩

theorem N₁_comm (x y : N₁) : x * y = y * x := by
  obtain ⟨a, ha⟩ := N₁_shape x
  obtain ⟨b, hb⟩ := N₁_shape y
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  rw [ha, hb, up_mul, up_mul, add_comm]

open scoped Classical in
def single0 (y : v0.adicCompletion F) : A :=
  (⟨Pi.single v0 y, by
    filter_upwards [Filter.eventually_cofinite_ne v0] with v hv
    rw [Pi.single_eq_of_ne hv]
    exact (v.adicCompletionIntegers F).zero_mem⟩, 0)
theorem single0_here (y : v0.adicCompletion F) : evFin v0 (single0 y) = y := by
  classical
  exact Pi.single_eq_same _ _
theorem single0_away (y : v0.adicCompletion F) {v : FinP} (hv : v ≠ v0) :
    evFin v (single0 y) = 0 := by
  classical
  exact Pi.single_eq_of_ne hv _
theorem single0_inf (y : v0.adicCompletion F) (w : InfP) : evInf w (single0 y) = 0 := rfl

theorem sgn_conjugate {S : Type} [CommRing S] (r : S →+* k) (b : GL₂ S) :
    sgnGL2 (GeneralLinearGroup.map r (b * up 1 * b⁻¹)) = -1 := by
  simp only [map_mul, map_inv, map_up, map_one, sgn_up_one]
  rw [mul_comm _ (-1 : ℂˣ), mul_assoc, mul_inv_cancel, mul_one]

set_option maxHeartbeats 1600000 in
theorem odd_conjugate (g : G) :
    ∃ (u : N₁) (x : K0), x.1 = g⁻¹ * u.1 * g ∧ τ x = -1 := by
  obtain ⟨y, b, hb⟩ := local_conjugate (v0.adicCompletionIntegers F) (πFin v0 g)
  let z := g⁻¹ * up (single0 y) * g
  have h0 : πFin v0 z = GeneralLinearGroup.map (v0.adicCompletionIntegers F).subtype
      (b * up 1 * b⁻¹) := by
    unfold z πFin
    rw [map_mul, map_mul, map_inv, map_up, single0_here]
    exact hb
  have hf (v : FinP) (hv : v ≠ v0) : πFin v z = 1 := by
    unfold z πFin
    rw [map_mul, map_mul, map_inv, map_up, single0_away _ hv, up_zero, mul_one, inv_mul_cancel]
  have hi (w : InfP) : πInf w z = 1 := by
    unfold z πInf
    rw [map_mul, map_mul, map_inv, map_up, single0_inf, up_zero, mul_one, inv_mul_cancel]
  let x : K0 := ⟨z, supported_mem v0 z ⟨_, h0.symm⟩ hf hi⟩
  refine ⟨⟨_, up_mem (single0 y)⟩, x, rfl, ?_⟩
  have hI : redInf x = 1 := (redInf_at x 1 (by rw [map_one]; exact hi _)).trans (map_one _)
  rw [τ_apply, hI, sgn_one, mul_one, red0_at x _ h0, sgn_conjugate]

theorem odd_at_one : ∃ u : N₁, ∃ h : u.1 ∈ K0, τ ⟨u.1,h⟩ = -1 := by
  obtain ⟨u, x, h, hx⟩ := odd_conjugate 1
  rw [inv_one, one_mul, mul_one] at h
  refine ⟨u, h ▸ x.2, ?_⟩
  exact (congrArg τ (Subtype.ext h.symm)).trans hx

end Cusp

section Openness
variable {L : Type} [Field L] [Valued L ℤᵐ⁰] (e : A →+* L) (ρ : O_A →+* k)
  (hz : ∀ a : O_A, ρ a = 0 ↔ Valued.v (e a.1) < 1)
include hz

set_option synthInstance.maxHeartbeats 180000 in
theorem red_near (x : K0)
    (hx : ∀ i j, Valued.v (e (x.1.val i j) - e ((1 : G).val i j)) < 1) :
    GeneralLinearGroup.map ρ (liftK x) = 1 := by
  have h : GeneralLinearGroup.map ρ (liftK x) = GeneralLinearGroup.map ρ (liftK 1) := by
    apply GeneralLinearGroup.ext
    intro i j
    rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, ← sub_eq_zero,
      ← map_sub, hz]
    change Valued.v (e (((liftK x).val i j).1 - ((liftK 1).val i j).1)) < 1
    rw [map_sub]
    have hentry (y : K0) : ((liftK y).val i j).1 = y.1.val i j := integral_entry O_A y i j
    rw [hentry, hentry]
    exact hx i j
  rw [h, map_one, map_one]

theorem red_open (he : Continuous e) :
    IsOpen (((GeneralLinearGroup.map ρ).comp liftK).ker : Set K0) := by
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have hv : ∀ᶠ x : K0 in 𝓝 1, ∀ i j, Valued.v (e (x.1.val i j) - e ((1 : G).val i j)) < 1 := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    have hc : Continuous (fun x : K0 => e (x.1.val i j)) :=
      he.comp ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j)
    have hn : {y : L | Valued.v (y - e ((1 : G).val i j)) < 1} ∈ 𝓝 (e ((1 : G).val i j)) :=
      Valued.mem_nhds.mpr ⟨1, fun _ hy => (Valuation.restrict_lt_one_iff _).mp hy⟩
    exact hc.continuousAt (x := 1) hn
  exact hv.mono fun x hx => red_near e ρ hz x hx
end Openness

theorem evFin_continuous (v : FinP) : Continuous (evFin v) := by
  have he : Continuous (fun a : FiniteAdeleRing Afin F => a v) :=
    RestrictedProduct.continuous_eval (R := fun w : FinP => w.adicCompletion F)
      (A := fun w : FinP => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
      (𝓕 := Filter.cofinite) v
  exact he.comp continuous_fst

theorem evInf_continuous (w : InfP) : Continuous (evInf w) :=
  (continuous_apply w).comp continuous_snd

theorem K_open_isOpen : IsOpen (K_open : Set K0) :=
  (red_open (evFin v0) ρ0 rho0_zero (evFin_continuous v0)).inter
    (red_open (evInf wInf) ρInf rhoI_zero (evInf_continuous wInf))

theorem K1_isOpen : IsOpen (K1 : Set K0) :=
  Subgroup.isOpen_mono K_open_le K_open_isOpen

theorem τ_eq_one (x : K0)
    (hf : ∀ (i j : Fin 2) (v : FinP), (x.1.val i j).1 v = if i = j then 1 else 0)
    (hi : ∀ i j : Fin 2, Valued.v ((x.1.val i j).2 wInf - (if i = j then 1 else 0)) < 1) :
    τ x = 1 := by
  change x ∈ K1
  refine K_open_le ?_
  constructor
  · apply red_near (evFin v0) ρ0 rho0_zero x
    intro i j
    rw [Units.val_one, Matrix.one_apply, apply_ite (evFin v0), map_one, map_zero]
    change Valued.v ((x.1.val i j).1 v0 - (if i = j then 1 else 0)) < 1
    rw [hf, sub_self, map_zero]
    exact zero_lt_one
  · apply red_near (evInf wInf) ρInf rhoI_zero x
    intro i j
    rw [Units.val_one, Matrix.one_apply, apply_ite (evInf wInf), map_one, map_zero]
    exact hi i j

end LocalTau
end

noncomputable section
namespace LocalHecke
open LocalTau Matrix IsDedekindDomain
local instance locDec : DecidableEq LocalTau.F := LocalTau.decF
local instance locDvr : IsDiscreteValuationRing LocalTau.Ainf := LocalTau.dvr
local instance locFrac : IsFractionRing LocalTau.Ainf LocalTau.F := LocalTau.frac

abbrev Gv (v : FinP) := GL₂ (v.adicCompletion F)
abbrev Kv (v : FinP) : Subgroup (Gv v) :=
  (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range

abbrev AtPlace (v : FinP) (ιv : Gv v →* G) : Prop :=
  ∀ (x : Gv v) (i j : Fin 2),
    ((ιv x).val i j).1 v = x.val i j ∧
    (∀ v' : FinP, v' ≠ v → ((ιv x).val i j).1 v' = if i = j then 1 else 0) ∧
    (∀ w : InfP, ((ιv x).val i j).2 w = if i = j then 1 else 0)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem red_one {L : Type} [Field L] (O : ValuationSubring L)
    (e : A →+* L) (p : O_A →+* O) (r : O →+* k)
    (hp : ∀ a : O_A, (p a : L) = e a.val) (z : K0)
    (hz : ∀ i j, e (z.1.val i j) = if i = j then 1 else 0) :
    GeneralLinearGroup.map (r.comp p) (liftK z) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  have h : p ((liftK z).val i j) = if i = j then 1 else 0 := by
    apply Subtype.ext
    rw [hp, show ((liftK z).val i j).1 = z.1.val i j from integral_entry O_A z i j, hz]
    split <;> rfl
  rw [GeneralLinearGroup.map_apply, RingHom.comp_apply, h, Units.val_one, Matrix.one_apply]
  split <;> simp

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem kv_tau {v : FinP} (hv : v ≠ v0) (ιv : Gv v →* G) (hι : AtPlace v ιv)
    (h : Gv v) (hh : h ∈ Kv v) : ∃ z : K0, z.val = ιv h ∧ τ z = 1 := by
  have hi (u : Gv v) (hu : u ∈ Kv v) (i j : Fin 2) : (ιv u).val i j ∈ O_A := by
    refine ⟨fun t => ?_, fun w => ?_⟩
    · by_cases ht : t = v
      · subst t
        rw [(hι u i j).1]
        obtain ⟨b, rfl⟩ := hu
        exact (b.val i j).property
      · rw [(hι u i j).2.1 t ht]
        split <;> simp
    · rw [(hι u i j).2.2 w]
      split <;> simp
  have hz : ιv h ∈ K0 := by
    apply integral_mem O_A (hi h hh)
    change ∀ i j, ((ιv h)⁻¹).val i j ∈ O_A
    rw [← map_inv]
    exact hi _ ((Kv v).inv_mem hh)
  let z : K0 := ⟨ιv h, hz⟩
  refine ⟨z, rfl, ?_⟩
  have h0 : red0 z = 1 :=
    red_one _ (evFin v0) pr0 (residue0.toRingHom.comp (IsLocalRing.residue _))
      (fun _ => rfl) z (fun i j => (hι h i j).2.1 v0 hv.symm)
  have hinf : redInf z = 1 :=
    red_one _ (evInf wInf) prInf (residueInf.toRingHom.comp (IsLocalRing.residue _))
      (fun _ => rfl) z (fun i j => (hι h i j).2.2 wInf)
  rw [τ_apply, h0, hinf, map_one, mul_one]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem proj_ext {a b : G}
    (hf : ∀ v : FinP, GeneralLinearGroup.map (evFin v) a = GeneralLinearGroup.map (evFin v) b)
    (hi : ∀ w : InfP, GeneralLinearGroup.map (evInf w) a = GeneralLinearGroup.map (evInf w) b) :
    a = b := by
  refine GeneralLinearGroup.ext fun i j => Prod.ext (FiniteAdeleRing.ext F fun v => ?_)
    (funext fun w => ?_)
  · exact congrArg (fun z : Gv v => z.val i j) (hf v)
  · exact congrArg (fun z : GL₂ (w.adicCompletion F) => z.val i j) (hi w)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem kv_conj {v : FinP} (ιv : Gv v →* G) (hι : AtPlace v ιv)
    (z : K0) : ∃ h ∈ Kv v, ∀ x : Gv v, z.val * ιv x = ιv (h * x * h⁻¹) * z.val := by
  let πv := GeneralLinearGroup.map (n := Fin 2) (evFin v)
  let p : O_A →+* v.adicCompletionIntegers F :=
    ((evFin v).comp O_A.subtype).codRestrict (v.adicCompletionIntegers F).toSubring
      (fun a => a.2.1 v)
  have hm : πv z.1 ∈ Kv v := by
    refine ⟨GeneralLinearGroup.map p (liftK z), GeneralLinearGroup.ext fun i j => ?_⟩
    exact congrArg (evFin v) (integral_entry O_A z i j)
  refine ⟨πv z.1, hm, fun x => proj_ext (fun t => ?_) (fun w => ?_)⟩
  · rw [map_mul, map_mul]
    by_cases ht : t = v
    · subst t
      have he (y : Gv v) : GeneralLinearGroup.map (evFin v) (ιv y) = y :=
        GeneralLinearGroup.ext fun i j => (hι y i j).1
      rw [he, he, mul_assoc _ (πv z.1)⁻¹, inv_mul_cancel, mul_one]
    · have he (y : Gv v) : GeneralLinearGroup.map (evFin t) (ιv y) = 1 := by
        apply GeneralLinearGroup.ext
        intro i j
        rw [Units.val_one, Matrix.one_apply]
        exact (hι y i j).2.1 t ht
      rw [he, he, mul_one, one_mul]
  · have he (y : Gv v) : GeneralLinearGroup.map (evInf w) (ιv y) = 1 := by
      apply GeneralLinearGroup.ext
      intro i j
      rw [Units.val_one, Matrix.one_apply]
      exact (hι y i j).2.2 w
    rw [map_mul, map_mul, he, he, mul_one, one_mul]

end LocalHecke
end
