import Mathlib
import Conjectures.CenterManuscripts.FieldPlaceFinitePoles

/- A two-chart proof. Interpolate principal parts on each affine chart. The
difference is regular where the charts overlap. After a power of the coordinate
clears the missing fibre, finite generation of the normalization leaves only
finitely many Laurent monomials modulo functions regular on either chart. -/
namespace CurveParts
open ModelPlace IsDedekindDomain

section Affine

variable {C F : Type} [CommRing C] [IsDedekindDomain C]
  [Field F] [Algebra C F] [IsFractionRing C F]

theorem kill (p : HeightOneSpectrum C) (x : F) :
    ∃ n : ℕ, ∀ a ∈ p.asIdeal ^ n,
      algebraMap C F a * x ∈ (p.valuation F).valuationSubring := by
  let u := p.valuation F x
  refine ⟨u.log.toNat,fun a ha => ?_⟩
  rw [Valuation.mem_valuationSubring_iff,map_mul,p.valuation_of_algebraMap]
  have b := (p.intValuation_le_pow_iff_mem a _).mpr ha
  change p.intValuation a * u ≤ 1
  refine (mul_le_mul_left b u).trans ?_
  by_cases he : u = 0
  · simp [he]
  calc
    _ = WithZero.exp (-(u.log.toNat : ℤ) + u.log) := by
      rw [WithZero.exp_add, WithZero.exp_log he]
    _ ≤ WithZero.exp (0 : ℤ) := WithZero.exp_le_exp.mpr (by omega)
    _ = 1 := WithZero.exp_zero

/-- A multiplier which preserves the class at p and zeroes it at q. -/
theorem separate (p q : HeightOneSpectrum C) (hpq : p ≠ q) (x : F) :
    ∃ a : C, x - algebraMap C F a*x ∈ (p.valuation F).valuationSubring ∧
      algebraMap C F a*x ∈ (q.valuation F).valuationSubring := by
  obtain ⟨m,hm⟩ := kill p x
  obtain ⟨n,hn⟩ := kill q x
  have h : (1:C) ∈ p.asIdeal^m ⊔ q.asIdeal^n := by
    rw [Ideal.isCoprime_iff_sup_eq.mp (p.isCoprime_pow_of_ne q hpq m n)]
    exact Submodule.mem_top
  obtain ⟨d,hd,a,ha,hda⟩ := Submodule.mem_sup.mp h
  refine ⟨a,?_,hn a ha⟩
  simpa [show d = 1-a by rw [← hda,add_sub_cancel_right],sub_mul] using hm d hd

theorem localPart (p : HeightOneSpectrum C) (x : F) :
    ∃ y : F, x-y ∈ (p.valuation F).valuationSubring ∧
      ∀ q : HeightOneSpectrum C, q ≠ p → y ∈ (q.valuation F).valuationSubring := by
  classical
  have adjust (s : Finset (HeightOneSpectrum C)) :
      ∃ a : C, x - algebraMap C F a*x ∈ (p.valuation F).valuationSubring ∧
        ∀ q ∈ s, q ≠ p → algebraMap C F a*x ∈ (q.valuation F).valuationSubring := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert q s _ ih =>
      obtain ⟨a,ha,good⟩ := ih
      by_cases hq : q = p
      · exact ⟨a,ha,by simpa [hq] using good⟩
      obtain ⟨b,hb,hq'⟩ := separate p q (Ne.symm hq) x
      have reg (r : HeightOneSpectrum C) (z : C) :
          algebraMap C F z ∈ (r.valuation F).valuationSubring :=
        (Valuation.mem_valuationSubring_iff _ _).mpr (r.valuation_le_one z)
      refine ⟨a*b,?_,?_⟩
      · rw [map_mul,show x-algebraMap C F a*algebraMap C F b*x =
          (x-algebraMap C F a*x)+algebraMap C F a*(x-algebraMap C F b*x) by ring]
        exact (p.valuation F).valuationSubring.toSubring.add_mem ha
          ((p.valuation F).valuationSubring.toSubring.mul_mem (reg p a) hb)
      intro r hr ne
      rw [map_mul,mul_assoc]
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact (r.valuation F).valuationSubring.toSubring.mul_mem (reg r a) hq'
      rw [mul_left_comm]
      exact (r.valuation F).valuationSubring.toSubring.mul_mem (reg r b) (good r hr ne)
  obtain ⟨a,ha,good⟩ := adjust (HeightOneSpectrum.Support.finite C x).toFinset
  refine ⟨_,ha,fun q hq => ?_⟩
  by_cases h : 1 < q.valuation F x
  · exact good q ((Set.Finite.mem_toFinset _).mpr h) hq
  rw [Valuation.mem_valuationSubring_iff,map_mul]
  exact (mul_le_mul_left (q.valuation_le_one a) _).trans (by rw [one_mul];exact not_lt.mp h)

end Affine

variable {K F : Type} [Field K] [Field F] [Algebra K F]

abbrev Places (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}

def placeVal (v : Places K F) : ValuationSubring F := ⟨v.1.toSubring,v.2.2⟩

theorem nt (v : Places K F) : placeVal v ≠ ⊤ := by
  intro h
  apply v.2.1
  apply top_unique
  intro x _
  change x ∈ placeVal v
  rw [h]
  trivial

theorem valInj : Function.Injective (placeVal (K:=K) (F:=F)) := by
  intro v w h
  exact Subtype.ext (Subalgebra.ext fun z => show z ∈ placeVal v ↔ z ∈ placeVal w from h ▸ Iff.rfl)

def reg (K : Type) [Field K] [Algebra K F] (t : F) : Subalgebra K F :=
  { add_mem' := fun ha hb v h => v.1.add_mem (ha v h) (hb v h)
    carrier := {z | ∀ v : Places K F, t ∈ v.1 → z ∈ v.1}
    zero_mem' := fun v _ => v.1.zero_mem
    one_mem' := fun v _ => v.1.one_mem
    mul_mem' := fun ha hb v h => v.1.mul_mem (ha v h) (hb v h)
    algebraMap_mem' := fun c v _ => v.1.algebraMap_mem c }

theorem reg_iff {t z : F} : z ∈ reg K t ↔ ∀ v : Places K F, t ∈ v.1 → z ∈ v.1 := Iff.rfl

def Approx (K : Type) [Field K] [Algebra K F] (t : F) :=
  ∀ v : Places K F, t ∈ v.1 → ∀ x : F, ∃ y : F,
    x-y ∈ v.1 ∧ ∀ w : Places K F, t ∈ w.1 → w ≠ v → y ∈ w.1

def Generates (K : Type) [Field K] [Algebra K F] (t : F) :=
  ∃ s : Finset F, (∀ z ∈ s, z ∈ reg K t) ∧ ∀ M : Submodule K F,
    (∀ z ∈ M, t*z ∈ M) → (∀ z ∈ s, z ∈ M) → ∀ z ∈ reg K t, z ∈ M

/-- Local representatives exist by separating the two centres on the
normalization. No choice of local parameters or residue fields is needed. -/
theorem approxBy (C : Type) [CommRing C] [IsDedekindDomain C]
    [Algebra C F] [IsFractionRing C F] (t : F)
    (inc : ∀ z : C, algebraMap C F z ∈ reg K t) : Approx K t := by
  intro v hv x
  obtain ⟨p,hp⟩ := center C (placeVal v) (nt v) (fun z => reg_iff.mp (inc z) v hv)
  obtain ⟨y,h1,h2⟩ := localPart p x
  refine ⟨y,?_,fun w hw ne => ?_⟩
  · change x-y ∈ placeVal v
    rwa [hp]
  obtain ⟨q,hq⟩ := center C (placeVal w) (nt w) (fun z => reg_iff.mp (inc z) w hw)
  change y ∈ placeVal w
  rw [hq]
  exact h2 q fun e => ne (valInj (hq.trans (e ▸ hp.symm)))

/-- Membership in the normalized affine model can be tested at all
nontrivial valuation rings on the chart. -/
theorem affineReg (C : Type) [CommRing C] [IsDedekindDomain C]
    [Algebra C F] [IsFractionRing C F] {t x : F}
    (inc : ∀ W : ValuationSubring F, (∀ c : C, algebraMap C F c ∈ W) →
       (∀ k : K, algebraMap K F k ∈ W) ∧ t ∈ W)
    (hx : x ∈ reg K t) : ∃ z : C, algebraMap C F z = x := by
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one F x
  intro p
  let W := (p.valuation F).valuationSubring
  obtain ⟨hK,ht⟩ := inc W fun c => (Valuation.mem_valuationSubring_iff _ _).mpr (p.valuation_le_one c)
  let A : Subalgebra K F := {W.toSubring with algebraMap_mem' := hK}
  rw [← Valuation.mem_valuationSubring_iff]
  change x ∈ A
  by_cases e : A = ⊤
  · rw [e];trivial
  exact reg_iff.mp hx ⟨A,e,W.mem_or_inv_mem⟩ ht

theorem stable {L : Type} [Field L] [Algebra K L] [Algebra L F] [IsScalarTower K L F]
    {b : L} (M : Submodule K F) (hM : ∀ z ∈ M, algebraMap L F b * z ∈ M)
    {a : L} (ha : a ∈ Algebra.adjoin K ({b} : Set L)) :
    ∀ z ∈ M, algebraMap L F a * z ∈ M := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => rwa [Set.mem_singleton_iff.mp ha]
  | algebraMap k =>
    intro z hz
    rw [← IsScalarTower.algebraMap_apply K L F,← Algebra.smul_def]
    exact M.smul_mem _ hz
  | add a b _ _ h g =>
    intro z hz
    rw [map_add,add_mul]
    exact M.add_mem (h z hz) (g z hz)
  | mul a b _ _ h g =>
    intro z hz
    rw [map_mul,mul_assoc]
    exact h _ (g z hz)

theorem affine {L : Type} [Field L] [CharZero L] [Algebra K L]
    [Algebra L F] [FiniteDimensional L F] [IsScalarTower K L F]
    (b : L) (gen : IntermediateField.adjoin K ({b} : Set L) = ⊤) :
    Approx K (algebraMap L F b) ∧ Generates K (algebraMap L F b) := by
  classical
  let A := Algebra.adjoin K ({b} : Set L)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := K) b).rangeRestrict_surjective
  have : IsFractionRing A L := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin K ({b} : Set L) := by rw [gen];trivial
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
  have : IsScalarTower A L F := inferInstance
  let C := integralClosure A F
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A L F C
  have : IsFractionRing C F := IsIntegralClosure.isFractionRing_of_finite_extension A L F C
  have : Module.Finite A C := IsIntegralClosure.finite A L F C
  have inside (z : C) : algebraMap C F z ∈ reg K (algebraMap L F b) := by
    rw [reg_iff]
    intro v hv
    have le : A ≤ v.1.comap (IsScalarTower.toAlgHom K L F) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hv)
    let V := placeVal v
    let i : A →+* V := (algebraMap A F).codRestrict V (fun a => le a.property)
    let : Algebra A V := i.toAlgebra
    have : IsScalarTower A V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h : IsIntegral V z.val := IsIntegral.tower_top (R := A) z.property
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
    change z.val ∈ V
    rw [← hy]
    exact y.property
  refine ⟨approxBy C _ inside, ?_⟩
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := A) (M := C))
  refine ⟨s.image (algebraMap C F),?_,?_⟩
  · intro z hz
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    exact inside c
  intro M hM hG z hz
  have base (W : ValuationSubring F) (h : ∀ c : C, algebraMap C F c ∈ W) :
      (∀ k : K, algebraMap K F k ∈ W) ∧ algebraMap L F b ∈ W := by
    have a (r : A) : algebraMap L F r.val ∈ W := by
      change algebraMap A F r ∈ W
      rw [IsScalarTower.algebraMap_apply A C F]
      exact h _
    refine ⟨fun k => ?_,a ⟨b,Algebra.subset_adjoin (Set.mem_singleton b)⟩⟩
    rw [IsScalarTower.algebraMap_apply K L F]
    exact a ⟨_,A.algebraMap_mem k⟩
  obtain ⟨c,rfl⟩ := affineReg C base hz
  clear hz
  have hc : c ∈ Submodule.span A (↑s : Set C) := by rw [hs]; trivial
  induction hc using Submodule.span_induction with
  | mem y hy => exact hG _ (Finset.mem_image_of_mem _ hy)
  | zero => simp
  | add x y _ _ hx hy => exact M.add_mem hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A C F]
    exact stable M hM r.property _ hx

def parts (K F : Type) [Field K] [Field F] [Algebra K F] :=
  {f : Places K F → F | {v | f v ∉ v.1}.Finite}

theorem interpolate {t : F} (h : Approx K t) (f : Places K F → F) (hf : f ∈ parts K F) :
    ∃ c : F, ∀ v : Places K F, t ∈ v.1 → f v - c ∈ v.1 := by
  classical
  have hf' : {v | f v ∉ v.1}.Finite := hf
  let s := hf'.toFinset
  have split (v : Places K F) : ∃ c : F, (t ∈ v.1 → f v - c ∈ v.1) ∧
      ∀ w : Places K F, t ∈ w.1 → w ≠ v → c ∈ w.1 := by
    by_cases e : t ∈ v.1
    · obtain ⟨c,b,g⟩ := h v e (f v)
      exact ⟨c,fun _ => b,g⟩
    exact ⟨0,fun he => (e he).elim,fun w _ _ => w.1.zero_mem⟩
  choose g good away using split
  refine ⟨∑ v ∈ s, g v,fun v hv => ?_⟩
  by_cases e : v ∈ s
  · rw [← Finset.add_sum_erase s g e,← sub_sub]
    exact v.1.sub_mem (good v hv) (v.1.sum_mem fun w hw =>
      away w v hv (Finset.mem_erase.mp hw).1.symm)
  have fv : f v ∈ v.1 := by simpa [s] using e
  exact v.1.sub_mem fv (v.1.sum_mem fun w hw => away w v hv fun he => e (he.symm ▸ hw))

def Overlap (K : Type) [Field K] [Algebra K F] (t z : F) :=
  ∀ v : Places K F, t ∈ v.1 → t⁻¹ ∈ v.1 → z ∈ v.1

/-- Inverting t in a valuation ring again gives a valuation ring.
Hence any element regular on the overlap has a local power denominator. -/
theorem localPower {t z : F} (ht : t ≠ 0) (hz : Overlap K t z) (v : Places K F)
    (hv : t ∈ v.1) : ∃ n : ℕ, t^n*z ∈ v.1 := by
  have base (a : F) (h : a ∈ v.1) : ∃ n : ℕ, t^n*a ∈ v.1 := ⟨0,by simpa⟩
  have up {n : ℕ} {a : F} (h : t^n*a ∈ v.1) (m : ℕ) : t^(m+n)*a ∈ v.1 := by
    rw [pow_add,mul_assoc]
    exact v.1.mul_mem (v.1.pow_mem hv m) h
  let R : Subalgebra K F :=
    { add_mem' := by
        rintro a b ⟨n,h⟩ ⟨m,k⟩
        exact ⟨n+m,by rw [mul_add];exact v.1.add_mem (by rw [add_comm]; exact up h m) (up k n)⟩
      carrier := {a | ∃ n : ℕ, t^n*a ∈ v.1}
      zero_mem' := base _ v.1.zero_mem
      one_mem' := base _ v.1.one_mem
      mul_mem' := by
        rintro a b ⟨n,h⟩ ⟨m,k⟩
        exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm]; exact v.1.mul_mem h k⟩
      algebraMap_mem' := fun a => base _ (v.1.algebraMap_mem a) }
  change z ∈ R
  by_cases e : R = ⊤
  · rw [e];trivial
  let w : Places K F := ⟨R,e,fun a => (v.2.2 a).imp (base a) (base a⁻¹)⟩
  exact hz w (base t hv) ⟨1,by simp [ht]⟩

theorem clearPower (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t z : F} (ht : t ≠ 0) (hz : Overlap K t z) :
    ∃ n : ℕ, ∀ m ≥ n, t^m*z ∈ reg K t := by
  classical
  have bound (v : Places K F) : ∃ n : ℕ, t ∈ v.1 → t^n*z ∈ v.1 := by
    by_cases hv : t ∈ v.1
    · obtain ⟨n,h⟩ := localPower ht hz v hv
      exact ⟨n,fun _ => h⟩
    exact ⟨0,fun h => (hv h).elim⟩
  choose b hb using bound
  let s := (poles z).toFinset
  refine ⟨s.sup b,fun m hm => reg_iff.mpr fun v hv => ?_⟩
  by_cases he : z ∈ v.1
  · exact v.1.mul_mem (v.1.pow_mem hv _) he
  have mem : v ∈ s := (poles z).mem_toFinset.mpr he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ((Finset.le_sup mem).trans hm : b v ≤ m)
  rw [add_comm,pow_add,mul_assoc]
  exact v.1.mul_mem (v.1.pow_mem hv _) (hb v hv)

/-- Only finitely many negative shifts of the chosen module generators
survive after quotienting by the two rings of regular functions. -/
theorem finiteWindow (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t : F} (ht : t ≠ 0) (hg : Generates K t) :
    ∃ s : Finset F, ∀ M : Submodule K F, (∀ z ∈ s, z ∈ M) →
      (∀ z ∈ reg K t, z ∈ M) → (∀ z ∈ reg K t⁻¹, z ∈ M) →
      ∀ z, Overlap K t z → z ∈ M := by
  classical
  obtain ⟨s,hs,gen⟩ := hg
  have cap (a : F) (ha : a ∈ s) : ∃ n : ℕ, ∀ m ≥ n, t⁻¹^m*a ∈ reg K t⁻¹ :=
    clearPower poles (inv_ne_zero ht) fun v _ hv =>
      reg_iff.mp (hs a ha) v (by rwa [inv_inv] at hv)
  choose! b hb using cap
  let shifts (a : F) := (Finset.range (b a)).image fun n => t⁻¹^n*a
  refine ⟨s.biUnion shifts,fun M hm hl hr z hz => ?_⟩
  let N : Submodule K F :=
    { add_mem' := by
        rintro a c ⟨ha,h⟩ ⟨hc,k⟩
        exact ⟨add_mem ha hc,fun n => by rw [mul_add];exact M.add_mem (h n) (k n)⟩
      carrier := {a | a ∈ reg K t ∧ ∀ n : ℕ, t⁻¹^n*a ∈ M}
      zero_mem' := ⟨zero_mem _,by simp⟩
      smul_mem' := by
        rintro c a ⟨ha,h⟩
        exact ⟨(reg K t).smul_mem ha c,fun n => by rw [mul_smul_comm];exact M.smul_mem _ (h n)⟩ }
  have stableN (a : F) (ha : a ∈ N) : t*a ∈ N := by
    have e : t*a ∈ reg K t := (reg K t).mul_mem (reg_iff.mpr fun _ h => h) ha.1
    refine ⟨e,fun n => ?_⟩
    cases n with
    | zero => simpa using hl _ e
    | succ n =>
      rw [pow_succ,mul_assoc,inv_mul_cancel_left₀ ht]
      exact ha.2 n
  have inc (a : F) (ha : a ∈ s) : a ∈ N := by
    refine ⟨hs a ha,fun n => ?_⟩
    rcases lt_or_ge n (b a) with h|h
    · exact hm _ (Finset.mem_biUnion.mpr ⟨a,ha,
        Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr h,rfl⟩⟩)
    exact hr _ (hb a ha n h)
  obtain ⟨n,hn⟩ := clearPower poles ht hz
  have e := (gen N stableN inc _ (hn n le_rfl)).2 n
  rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero n ht)] at e

theorem finiteSupport {f : Places K F → F} (hf : f ∈ Submodule.span K (parts K F)) :
    {v | f v ∉ v.1}.Finite := by
  induction hf using Submodule.span_induction with
  | mem _ h => exact h
  | zero => simp
  | add f g _ _ hf hg =>
    apply (hf.union hg).subset
    intro v h
    by_contra n
    exact h (v.1.add_mem (by by_contra e;exact n (.inl e)) (by by_contra e;exact n (.inr e)))
  | smul a f _ hf =>
    apply hf.subset
    intro v h e
    exact h (v.1.smul_mem e a)

theorem twoCharts (poles : ∀ x : F, {v : Places K F | x ∉ v.1}.Finite)
    {t : F} (ht : t ≠ 0) (hl : Approx K t) (hr : Approx K t⁻¹) (hg : Generates K t) :
    let A := Submodule.span K (parts K F)
    let B := Submodule.span K {f : Places K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}
    FiniteDimensional K (A ⧸ B.comap A.subtype) := by
  classical
  intro A B
  let N := B.comap A.subtype
  let put : F →ₗ[K] A :=
    { toFun := fun z => ⟨fun v => if t ∈ v.1 then 0 else z, by
        apply Submodule.subset_span
        apply (poles t).subset
        intro v h he
        exact h (by simp [he])⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext v
        change (if t ∈ v.1 then 0 else a+b) = (if t ∈ v.1 then 0 else a) + (if t ∈ v.1 then 0 else b)
        split <;> simp
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext v
        change (if t ∈ v.1 then 0 else c • a) = c • (if t ∈ v.1 then 0 else a)
        split <;> simp }
  let π := N.mkQ.comp put
  have zero (a : A) (c : F) (h : ∀ v, a.val v - c ∈ v.1) : N.mkQ a = 0 :=
    (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_comap.mpr
      (Submodule.subset_span (show a.val ∈ {f : Places K F → F | ∃ c : F, ∀ v, f v-c ∈ v.1} from ⟨c,h⟩)))
  have put_at (x : F) (v : Places K F) : (put x).val v = if t ∈ v.1 then 0 else x := rfl
  obtain ⟨s,hs⟩ := finiteWindow poles ht hg
  let M := Submodule.span K (↑(s.image π) : Set (A ⧸ N))
  have ml (z : F) (hz : z ∈ reg K t) : π z ∈ M := by
    have h : π z = 0 := by
      apply zero _ z
      intro v
      rw [put_at]
      split
      · simpa using v.1.neg_mem (reg_iff.mp hz v ‹_›)
      simp
    rw [h]
    exact M.zero_mem
  have mr (z : F) (hz : z ∈ reg K t⁻¹) : π z ∈ M := by
    have h : π z = 0 := by
      apply zero _ 0
      intro v
      rw [put_at,sub_zero]
      split
      · exact v.1.zero_mem
      exact reg_iff.mp hz v ((v.2.2 t).resolve_left ‹_›)
    rw [h]
    exact M.zero_mem
  have image : ∀ z, Overlap K t z → π z ∈ M :=
    hs (M.comap π) (fun z h => Submodule.subset_span (Finset.mem_image_of_mem π h)) ml mr
  apply Module.Finite.of_fg_top
  refine ⟨s.image π,top_unique ?_⟩
  intro y _
  obtain ⟨a,rfl⟩ := N.mkQ_surjective y
  have ha : a.val ∈ parts K F := finiteSupport a.property
  obtain ⟨c,hc⟩ := interpolate hl _ ha
  obtain ⟨d,hd⟩ := interpolate hr _ ha
  have hov : Overlap K t (d-c) := by
    intro v h k
    simpa using v.1.sub_mem (hc v h) (hd v k)
  have eq : N.mkQ a = π (d-c) := by
    apply sub_eq_zero.mp
    change N.mkQ a - N.mkQ (put (d-c)) = 0
    rw [← map_sub]
    apply zero _ c
    intro v
    change a.val v - (put (d-c)).val v - c ∈ v.1
    rw [put_at]
    split
    · rw [sub_zero]; exact hc v ‹_›
    rw [show a.val v - (d-c) - c = a.val v - d by abel]
    exact hd v ((v.2.2 t).resolve_left ‹_›)
  rw [eq]
  exact image _ hov

end CurveParts

theorem Conjectures.CenterManuscripts.FieldPolePrincipalParts : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; FiniteDimensional K (A ⧸ B.comap A.subtype)) := by
  intro V R g K F _ _ _ _ _ _ _
  let X : RatFunc K := RatFunc.X
  have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ := RatFunc.adjoin_X
  have inv : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have a := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
      (IntermediateField.mem_adjoin_simple_self K X⁻¹)
    rwa [inv_inv] at a
  obtain ⟨hl,hg⟩ := CurveParts.affine (F := F) X gen
  have hr := (CurveParts.affine (F := F) X⁻¹ inv).1
  rw [map_inv₀] at hr
  exact CurveParts.twoCharts (Conjectures.CenterManuscripts.FieldPlaceFinitePoles K F)
    ((map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr RatFunc.X_ne_zero) hl hr hg
