import Part02

section SourceOrbitReduction
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ} {Γ : Type} [Group Γ]

variable [Module.Finite ℂ A] (σ : Γ →* G)

theorem closed_spanning_of_generators {ι : Type} (w : ι → Γ)
    (gen : ∀ g, ∃ h ∈ Subgroup.closure (Set.range w), σ g = σ h)
    (hw : ClosedConjugacyTest (σ ∘ w) J) (sub : J ≤ G)
    (hj : ∀ u : Aˣ, (∀ p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
      (∀ v ∈ J, MvPolynomial.eval (fun l => l v.val) p = 0) →
      MvPolynomial.eval (fun l => l u.val) p = 0) → u ∈ J) :
    ClosedSpanningTuples σ J := by
  intro n _ t hs y hy
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    exact ⟨1,1,J.one_mem,J.one_mem,fun i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨j⟩ := he
    obtain ⟨c,hc,ec⟩ := orbit_product σ t hs
    obtain ⟨d,hd,ed⟩ := orbit_inverse σ t hs j
    obtain ⟨u,hu,_,eu⟩ := orbit_product_unit σ t hc hd ec ed hy hj
    choose r hr er using fun g => orbit_read (σ ∘ t) _ (hs g)
    obtain ⟨a,ha,ea⟩ := orbit_all_words σ t hd ed hy hr er w gen hw
    let b : G := ⟨u,sub hu⟩
    refine ⟨a,a⁻¹ * b,ha,J.mul_mem (J.inv_mem ha) hu,fun i => ?_⟩
    have e : y i * b⁻¹ = a * σ (t i) * a⁻¹ := by
      apply Subtype.ext
      apply Units.ext
      change (y i).val.val * (u⁻¹).val = _
      rw [eu]
      exact ea i
    change a * σ (t i) * (a⁻¹ * b) = y i
    rw [← mul_assoc,← e,inv_mul_cancel_right]


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitReduction


section SourceWeilOrbit
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {W V : Type} [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {D : WeilFrame W} {B : DualFrame W V} (P : LocalWD D B)

def LocalWD.weilTuple : Option (inertiaImage P.r D.degree.ker) → B.G
  | none => P.r D.frob
  | some i => i.val

omit [Module.Finite ℂ V] in
theorem LocalWD.finite_tuple : Finite (Option (inertiaImage P.r D.degree.ker)) := by
  let := P.inertiaFinite
  infer_instance

theorem LocalWD.spanning_of_weil_orbit
    (ho : ClosedConjugacyTest P.weilTuple B.J) : ClosedSpanningTuples P.r B.J := by
  have h (i : inertiaImage P.r D.degree.ker) : ∃ u : D.degree.ker, P.r u.val = i.val :=
    i.property
  choose r hr using h
  let w : Option (inertiaImage P.r D.degree.ker) → W :=
    fun i => Option.elim i D.frob fun a => (r a).val
  have he : P.r ∘ w = P.weilTuple := by
    funext i
    cases i with
    | none => rfl
    | some i => exact hr i
  apply closed_spanning_of_generators P.r w _ (he.symm ▸ ho) B.sub B.closed
  intro g
  let a := WeilSection.split D.degree D.frob D.degree_frob g
  let i : inertiaImage P.r D.degree.ker := ⟨P.r a.val,a,rfl⟩
  let m := (D.degree g).toAdd
  have hf : D.frob ∈ Subgroup.closure (Set.range w) := Subgroup.subset_closure ⟨none,rfl⟩
  have hi : (r i).val ∈ Subgroup.closure (Set.range w) := Subgroup.subset_closure ⟨some i,rfl⟩
  refine ⟨(r i).val * D.frob ^ m,Subgroup.mul_mem _ hi (Subgroup.zpow_mem _ hf m),?_⟩
  rw [map_mul,hr]
  change P.r g = P.r (g * (D.frob ^ m)⁻¹) * P.r (D.frob ^ m)
  rw [← map_mul,inv_mul_cancel_right]


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeilOrbit


section SourceShiftedSpanning
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {W V : Type} [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {D : WeilFrame W} {B : DualFrame W V} (P : LocalWD D B)

theorem LocalWD.shifted_spanning (σ : W →* B.G) (c : W → B.G)
    (hc : ∀ i (a : B.G), a.val ∈ B.J → Commute (c i) a)
    (ht : ∀ i, σ i = c i * P.r i) (hs : ∀ a : D.degree.ker, σ a.val = P.r a.val)
    (ho : ClosedConjugacyTest P.weilTuple B.J) : ClosedSpanningTuples σ B.J := by
  have h (i : inertiaImage P.r D.degree.ker) : ∃ u : D.degree.ker, P.r u.val = i.val :=
    i.property
  choose r hr using h
  let w : Option (inertiaImage P.r D.degree.ker) → W :=
    fun i => Option.elim i D.frob fun a => (r a).val
  have he : P.r ∘ w = P.weilTuple := by
    funext i
    cases i with
    | none => rfl
    | some i => exact hr i
  refine closed_spanning_of_generators σ w ?_ ?_ B.sub B.closed
  swap
  ·
    have e : σ ∘ w = fun i => c (w i) * P.weilTuple i := by
      rw [← he]
      exact funext fun i => ht (w i)
    rw [e]
    exact translate_closed_test (c ∘ w) (fun i => hc (w i)) ho
  intro g
  let a := WeilSection.split D.degree D.frob D.degree_frob g
  let i : inertiaImage P.r D.degree.ker := ⟨P.r a.val,a,rfl⟩
  let m := (D.degree g).toAdd
  have hf : D.frob ∈ Subgroup.closure (Set.range w) := Subgroup.subset_closure ⟨none,rfl⟩
  have hi : (r i).val ∈ Subgroup.closure (Set.range w) := Subgroup.subset_closure ⟨some i,rfl⟩
  refine ⟨(r i).val * D.frob ^ m,Subgroup.mul_mem _ hi (Subgroup.zpow_mem _ hf m),?_⟩
  have hq : σ (r i).val = σ a.val := (hs (r i)).trans ((hr i).trans (hs a).symm)
  rw [map_mul,hq]
  change σ g = σ (g * (D.frob ^ m)⁻¹) * σ (D.frob ^ m)
  rw [← map_mul,inv_mul_cancel_right]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceShiftedSpanning


section SourceSmoothOverOne
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem smooth_over_one [CharZero K] [Algebra.EssFiniteType K L] (x : L) :
    Algebra.FormallySmooth (Algebra.adjoin K {x}) L := by
  let E := IntermediateField.adjoin K {x}
  have : Algebra.EssFiniteType E L := Algebra.EssFiniteType.of_comp K E L
  have : Algebra.FormallySmooth E L := Algebra.FormallySmooth.of_perfectField
  have : Algebra.FormallySmooth (Algebra.adjoin K {x}) E :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallySmooth.comp _ E _

theorem dual_projection_nil {A : Type} [CommRing A] [Algebra A L]
    [Algebra A (DualNumber L)] (π : DualNumber L →ₐ[A] L) (h : ∀ y, π y = y.fst) :
    IsNilpotent (RingHom.ker π.toRingHom) := by
  refine ⟨2,?_⟩
  refine (_root_.pow_two (RingHom.ker π.toRingHom)).trans ?_
  rw [show (0 : Ideal (DualNumber L)) = ⊥ from rfl,eq_bot_iff,Ideal.mul_le]
  intro x hx y hy
  have ex : x.fst = 0 := (h x).symm.trans hx
  have ey : y.fst = 0 := (h y).symm.trans hy
  change x * y = 0
  ext <;> simp [fst_mul,snd_mul,ex,ey]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSmoothOverOne


section SourceAdjoinJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem adjoin_jet (x : L) (h : Transcendental K x) :
    ∃ f : Algebra.adjoin K {x} →ₐ[K] DualNumber L,
      (∀ y, (f y).fst = y.val) ∧ (f ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩).snd = 1 := by
  let a : Algebra.adjoin K {x} := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  let y : DualNumber L := inl x + inr 1
  let f := Algebra.adjoin.evalOfTranscendental x h y
  have e : f a = y := by
    have s := Algebra.adjoin.evalOfTranscendental_aeval (p := Polynomial.X) x h y
    simpa only [Polynomial.aeval_X] using s
  have k : (fstHom K L L).comp f = (Algebra.adjoin K {x}).val := by
    apply AlgHom.adjoin_ext
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    change (f a).fst = _
    rw [e]
    simp [y]
  refine ⟨f,fun z => DFunLike.congr_fun k z,?_⟩
  change (f a).snd = 1
  rw [e]
  simp [y]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjoinJet


section SourceFieldJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem field_jet [CharZero K] [Algebra.EssFiniteType K L] (x : L) (h : Transcendental K x) :
    ∃ d : L →ₐ[K] DualNumber L, (∀ y, (d y).fst = y) ∧ (d x).snd = 1 := by
  obtain ⟨f,hf,e⟩ := adjoin_jet x h
  let A := Algebra.adjoin K {x}
  let : Algebra A (DualNumber L) := f.toRingHom.toAlgebra
  have hs : Algebra.FormallySmooth A L := smooth_over_one x
  let π : DualNumber L →ₐ[A] L :=
    { (fstHom K L L).toRingHom with commutes' := fun y => hf y }
  have sur : Function.Surjective π := fun y => ⟨inl y,rfl⟩
  have nil := dual_projection_nil π (fun _ => rfl)
  let q := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) π sur nil
  have k (a : A) : q a.val = f a := q.commutes a
  let d : L →ₐ[K] DualNumber L :=
    { q.toRingHom with commutes' := fun a => (k (algebraMap K A a)).trans (f.commutes a) }
  refine ⟨d,fun y => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A L) π sur nil y,?_⟩
  let a : A := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  change (q a.val).snd = 1
  rw [k]
  exact e

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceFieldJet


section SourceJetSubalgebra
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

theorem jet_subalgebra [Algebra.FiniteType K A] (d : A →ₐ[K] DualNumber L) (u : L) :
    ∃ B : Subalgebra K L, Algebra.FiniteType K B ∧ u ∈ B ∧
      ∀ a : A, (d a).fst ∈ B ∧ (d a).snd ∈ B := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let t := insert u (((fun a => (d a).fst) '' (s : Set A)) ∪ ((fun a => (d a).snd) '' (s : Set A)))
  have ht : t.Finite := ((s.finite_toSet.image _).union (s.finite_toSet.image _)).insert u
  let B := Algebra.adjoin K t
  refine ⟨B,Algebra.FiniteType.adjoin_of_finite ht,Algebra.subset_adjoin (Set.mem_insert _ _),?_⟩
  intro a
  have ha : a ∈ Algebra.adjoin K (s : Set A) := by rw [hs]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inl ⟨x,hx,rfl⟩)),
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Or.inr ⟨x,hx,rfl⟩))⟩
  | algebraMap c =>
    rw [d.commutes]
    exact ⟨B.algebraMap_mem c,B.zero_mem⟩
  | add x y _ _ hx hy =>
    rw [map_add]
    exact ⟨B.add_mem hx.1 hy.1,B.add_mem hx.2 hy.2⟩
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact ⟨B.mul_mem hx.1 hy.1,B.add_mem (B.mul_mem hx.1 hy.2) (B.mul_mem hx.2 hy.1)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceJetSubalgebra


section SourceSpecializeJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

variable (d : A →ₐ[K] DualNumber L) (B : Subalgebra K L)
  (h : ∀ a, (d a).fst ∈ B ∧ (d a).snd ∈ B)

def jetBase (a : A) : B := ⟨(d a).fst,(h a).1⟩
def jetSlope (a : A) : B := ⟨(d a).snd,(h a).2⟩

def specializeJet (g : B →ₐ[K] K) : A →ₐ[K] DualNumber K where
  toFun a := inl (g (jetBase d B h a)) + inr (g (jetSlope d B h a))
  map_zero' := by
    have e : jetBase d B h 0 = 0 := Subtype.ext (by simp [jetBase])
    have k : jetSlope d B h 0 = 0 := Subtype.ext (by simp [jetSlope])
    simp [e,k]
  map_one' := by
    have e : jetBase d B h 1 = 1 := Subtype.ext (by simp [jetBase])
    have k : jetSlope d B h 1 = 0 := Subtype.ext (by simp [jetSlope])
    simp [e,k]
  map_add' x y := by
    have e : jetBase d B h (x+y) = jetBase d B h x + jetBase d B h y :=
      Subtype.ext (by simp [jetBase])
    have k : jetSlope d B h (x+y) = jetSlope d B h x + jetSlope d B h y :=
      Subtype.ext (by simp [jetSlope])
    ext <;> simp [e,k]
  map_mul' x y := by
    have e : jetBase d B h (x*y) = jetBase d B h x * jetBase d B h y :=
      Subtype.ext (by simp [jetBase])
    have k : jetSlope d B h (x*y) =
        jetBase d B h x * jetSlope d B h y + jetSlope d B h x * jetBase d B h y := by
      apply Subtype.ext
      simp only [jetSlope,jetBase,map_mul]
      rfl
    ext <;> simp [e,k]
  commutes' c := by
    have e : jetBase d B h (algebraMap K A c) = algebraMap K B c := by
      apply Subtype.ext
      simp only [jetBase,d.commutes]
      rfl
    have k : jetSlope d B h (algebraMap K A c) = 0 := by
      apply Subtype.ext
      simp only [jetSlope,d.commutes]
      rfl
    rw [e,k,g.commutes,map_zero,inr_zero,add_zero]
    rfl

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSpecializeJet


section SourceConstructiblePatch
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum Topology

variable {A : Type} [CommRing A]

theorem constructible_patch (x : PrimeSpectrum A) (s : Set (PrimeSpectrum A))
    (H : IsConstructible s) : x ∈ s →
    ∃ p : A, p ∉ x.asIdeal ∧ ∀ y : PrimeSpectrum A, x.asIdeal ≤ y.asIdeal →
      p ∉ y.asIdeal → y ∈ s := by
  induction s, H using IsConstructible.induction_of_isTopologicalBasis
      _ (isTopologicalBasis_basic_opens (R := A)) with
  | isCompact_basis i => exact isCompact_basicOpen _
  | sdiff i s hs =>
    rintro ⟨hx,hn⟩
    refine ⟨i,hx,?_⟩
    intro y hy hi
    refine ⟨hi,?_⟩
    intro he
    obtain ⟨j,hj,h⟩ := Set.mem_iUnion₂.mp he
    exact hn (Set.mem_iUnion₂.mpr ⟨j,hj,fun e => h (hy e)⟩)
  | union s hs t ht ih jh =>
    rintro (h|h)
    · obtain ⟨p,hp,k⟩ := ih h
      exact ⟨p,hp,fun y hy e => Or.inl (k y hy e)⟩
    · obtain ⟨p,hp,k⟩ := jh h
      exact ⟨p,hp,fun y hy e => Or.inr (k y hy e)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceConstructiblePatch


section SourcePrimePatch
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum
variable {K A S : Type} [Field K] [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] [Algebra.FiniteType K S]

theorem prime_patch [IsNoetherianRing A] [IsDomain S] (f : A →ₐ[K] S) :
    ∃ p : A, f p ≠ 0 ∧ ∀ y : PrimeSpectrum A, RingHom.ker f ≤ y.asIdeal →
      p ∉ y.asIdeal → ∃ z : PrimeSpectrum S, comap f.toRingHom z = y := by
  have hf : f.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    rw [show f.toRingHom.comp (algebraMap K A) = algebraMap K S from f.comp_algebraMap,RingHom.finiteType_algebraMap]
    infer_instance
  let z : PrimeSpectrum S := ⟨⊥,inferInstance⟩
  let x := comap f.toRingHom z
  have e : x.asIdeal = RingHom.ker f := rfl
  have hc := isConstructible_range_comap (RingHom.FinitePresentation.of_finiteType.mp hf)
  obtain ⟨p,hp,h⟩ := constructible_patch x _ hc ⟨z,rfl⟩
  rw [e] at hp h
  exact ⟨p,hp,h⟩

theorem point_over_prime [IsAlgClosed K] (z : PrimeSpectrum S) :
    ∃ g : S →ₐ[K] K, z.asIdeal ≤ RingHom.ker g := by
  obtain ⟨M,hM,hz⟩ := Ideal.exists_le_maximal _ z.isPrime.ne_top
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing K (S ⧸ M)
  let l : S ⧸ M →ₐ[K] K := IsAlgClosed.lift
  refine ⟨l.comp (Ideal.Quotient.mkₐ K M),?_⟩
  intro x hx
  change l (Ideal.Quotient.mk M x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hz hx),map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePrimePatch


section SourceSpecializeNonzero
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

theorem specialize_nonzero [IsAlgClosed K] [Algebra.FiniteType K A]
    (d : A →ₐ[K] DualNumber L) (a u : A) (ha : (d a).snd = 1) (hu : (d u).fst ≠ 0) :
    ∃ e : A →ₐ[K] DualNumber K, (e a).snd = 1 ∧ (e u).fst ≠ 0 := by
  obtain ⟨B,hB,hi,h⟩ := jet_subalgebra d (d u).fst⁻¹
  obtain ⟨g,_⟩ := point_over_prime (K := K) (⟨⊥,inferInstance⟩ : PrimeSpectrum B)
  have k : jetSlope d B h a = 1 := Subtype.ext ha
  let y : B := ⟨_,hi⟩
  have e : jetBase d B h u * y = 1 := Subtype.ext (mul_inv_cancel₀ hu)
  have nz : g (jetBase d B h u) ≠ 0 := by
    intro he
    have eq := congrArg g e
    rw [map_mul,he,zero_mul,map_one] at eq
    exact zero_ne_one eq
  refine ⟨specializeJet d B h g,?_,?_⟩
  · simp [specializeJet,k]
  · simpa [specializeJet] using nz

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSpecializeNonzero


section SourceNonconstantJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

variable [IsAlgClosed K] [CharZero K] [IsDomain A] [Algebra.FiniteType K A]

theorem nonconstant_jet (a u : A) (ha : ∀ c : K, algebraMap K A c ≠ a) (hu : u ≠ 0) :
    ∃ e : A →ₐ[K] DualNumber K, (e a).snd = 1 ∧ (e u).fst ≠ 0 := by
  let E := FractionRing A
  have : Algebra.EssFiniteType A E :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  have : Algebra.EssFiniteType K E := Algebra.EssFiniteType.comp K A E
  let i : A →ₐ[K] E := IsScalarTower.toAlgHom K A E
  have hinj : Function.Injective i := IsFractionRing.injective A E
  have h : Transcendental K (i a) := by
    intro h
    let v : integralClosure K E := ⟨i a,h.isIntegral⟩
    obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2 v
    apply ha c
    apply hinj
    rw [i.commutes]
    exact congrArg Subtype.val hc
  obtain ⟨d,hd,k⟩ := field_jet _ h
  apply specialize_nonzero (d.comp i) a u k
  rw [AlgHom.comp_apply,hd]
  exact (map_ne_zero_iff i hinj).mpr hu

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNonconstantJet


section SourceProportionalJets
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

theorem quotient_test (b q : DualNumber K) (hb : b.fst ≠ 0) (hq : q.snd = 1) :
    (b*q).snd * b.fst ≠ (b*q).fst * b.snd := by
  change (b.fst * q.snd + b.snd * q.fst) * b.fst ≠ b.fst * q.fst * b.snd
  rw [hq]
  intro h
  apply mul_ne_zero hb hb
  linear_combination h

theorem proportional_of_jets [IsAlgClosed K] [CharZero K] [IsDomain A] [Algebra.FiniteType K A]
    (a b : A) (hb : b ≠ 0)
    (h : ∀ d : A →ₐ[K] DualNumber K, (d b).fst ≠ 0 →
      (d a).snd * (d b).fst = (d a).fst * (d b).snd) :
    ∃ c : K, a = b * algebraMap K A c := by
  let B := Localization.Away b
  have : IsDomain B := Localization.Away.isDomain hb
  have : Algebra.FiniteType K B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let i := IsScalarTower.toAlgHom K A B
  have inj : Function.Injective i := IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  let q := IsLocalization.Away.invSelf b (S := B) * i a
  have e : i a = i b * q := by
    change i a = algebraMap A B b * _
    unfold q
    rw [← mul_assoc,IsLocalization.Away.mul_invSelf,one_mul]
  by_contra! hn
  have nc (c : K) : algebraMap K B c ≠ q := by
    intro k
    apply hn c
    apply inj
    rw [map_mul,i.commutes,k,← e]
  obtain ⟨d,hd,he⟩ := nonconstant_jet q (i b) nc ((map_ne_zero_iff i inj).mpr hb)
  have t := h (d.comp i) he
  rw [AlgHom.comp_apply,AlgHom.comp_apply,e,map_mul] at t
  exact quotient_test (d (i b)) (d q) he hd t

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceProportionalJets


section SourceSeparatedKernel
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {A X : Type} [CommRing A] [Algebra ℂ A] (ev : X → A →ₐ[ℂ] ℂ)

inductive Separated : ℕ → (X → A) → Prop where
  | zero : Separated 0 (fun _ => 0)
  | step {n : ℕ} {f : X → A} (a b : A) (h : Separated n f) :
      Separated (n+1) (fun y => (ev y b) • a + f y)

variable {ev} {n : ℕ} {f : X → A}

theorem Separated.flip (h : Separated ev n f) (x : X) :
    ∃ q : A, ∀ y, ev x (f y) = ev y q := by
  induction h with
  | zero => exact ⟨0,fun _ => by simp⟩
  | @step n f a b _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨(ev x a) • b + q,?_⟩
    intro y
    rw [map_add,map_add,map_smul,map_smul,hq,smul_eq_mul,smul_eq_mul,mul_comm]

theorem Separated.applyLinear (h : Separated ev n f) (l : A →ₗ[ℂ] A) :
    Separated ev n (fun y => l (f y)) := by
  induction h with
  | zero =>
    simp only [map_zero]
    exact .zero
  | step a b _ ih =>
    simp only [map_add,map_smul]
    exact .step _ _ ih

theorem Separated.pointwise_zero [IsDomain A] (h : Separated ev n f)
    (det : ∀ p : A, (∀ x, ev x p = 0) → p = 0)
    (a : A) (ha : a ≠ 0) (d : ∀ y, ev y (f y) = 0)
    (line : ∀ y, ∃ c : ℂ, f y = a * algebraMap ℂ A c) : ∀ y, f y = 0 := by
  intro y
  apply det
  intro x
  obtain ⟨q,hq⟩ := h.flip x
  have e : a * q = 0 := by
    apply det
    intro z
    obtain ⟨c,hc⟩ := line z
    have k := d z
    rw [hc,map_mul,AlgHom.commutes,show algebraMap ℂ ℂ c = c from rfl] at k
    rw [map_mul,← hq,hc,map_mul,AlgHom.commutes,show algebraMap ℂ ℂ c = c from rfl,
      mul_left_comm,k,mul_zero]
  rw [hq,(mul_eq_zero.mp e).resolve_left ha,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSeparatedKernel


section SourceFiniteSeparated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {A X : Type} [CommRing A] [Algebra ℂ A] (ev : X → A →ₐ[ℂ] ℂ)

def FiniteSum (f : X → A) : Prop := ∃ n, Separated ev n f

theorem tensor_piece (a b : A) : FiniteSum ev (fun y => ev y b • a) := by
  refine ⟨1,?_⟩
  simpa only [add_zero] using Separated.step a b (Separated.zero (ev := ev))

theorem tensor_const (a : A) : FiniteSum ev (fun _ => a) := by
  simpa only [map_one,one_smul] using tensor_piece ev a 1

variable {ev} {f g : X → A}

theorem FiniteSum.add (h : FiniteSum ev f) (k : FiniteSum ev g) :
    FiniteSum ev (fun x => f x + g x) := by
  obtain ⟨n,h⟩ := h
  induction h with
  | zero => simpa only [zero_add] using k
  | step a b _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+1,?_⟩
    simp only [add_assoc]
    exact .step a b hm

theorem FiniteSum.piece_mul (a b : A) (h : FiniteSum ev f) :
    FiniteSum ev (fun x => ev x b • a * f x) := by
  obtain ⟨n,h⟩ := h
  induction h with
  | zero => simpa only [mul_zero] using tensor_const ev (0 : A)
  | @step n g c d _ ih =>
    simp only [mul_add]
    apply FiniteSum.add _ ih
    simpa only [map_mul,← smul_smul,smul_mul_assoc,mul_smul_comm] using tensor_piece ev (a*c) (d*b)

theorem FiniteSum.mul (h : FiniteSum ev f) (k : FiniteSum ev g) :
    FiniteSum ev (fun x => f x * g x) := by
  obtain ⟨n,h⟩ := h
  induction h with
  | zero => simpa only [zero_mul] using tensor_const ev (0 : A)
  | step a b _ ih =>
    simp only [add_mul]
    exact (k.piece_mul a b).add ih

theorem FiniteSum.sum {ι : Type} (s : Finset ι) (f : ι → X → A)
    (h : ∀ i, FiniteSum ev (f i)) : FiniteSum ev (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tensor_const ev (0 : A)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceFiniteSeparated


section SourceEnoughDirections
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {A X : Type} [CommRing A] [Algebra ℂ A] (ev : X → A →ₐ[ℂ] ℂ)

def Along (R : X → X → Prop) (l : A →ₗ[ℂ] A) : Prop :=
  ∀ (y : X) (p : A), (∀ x, R x y → ev x p = 0) → ∀ x, R x y → ev x (l p) = 0

def EnoughDirections (R : X → X → Prop) : Prop :=
  ∀ d : A →ₐ[ℂ] DualNumber ℂ, ∃ (x : X) (l : A →ₗ[ℂ] A), Along ev R l ∧
    (∀ p, (d p).fst = ev x p) ∧ ∀ p, (d p).snd = ev x (l p)

def eliminateLine (a : A) (l : A →ₗ[ℂ] A) : A →ₗ[ℂ] A :=
  a • l - l a • LinearMap.id

theorem eliminate_apply (a p : A) (l : A →ₗ[ℂ] A) :
    eliminateLine a l p = a * l p - l a * p := rfl

variable {ev} {R : X → X → Prop}

theorem Along.eliminate (a : A) {l : A →ₗ[ℂ] A} (h : Along ev R l) :
    Along ev R (eliminateLine a l) := by
  intro y p hp x hx
  rw [eliminate_apply,map_sub,map_mul,map_mul,h y p hp x hx,hp x hx,mul_zero,mul_zero,sub_self]

theorem EnoughDirections.ratio [IsDomain A] [Algebra.FiniteType ℂ A] (hd : EnoughDirections ev R)
    (p a : A) (ha : a ≠ 0)
    (h : ∀ l : A →ₗ[ℂ] A, Along ev R l → eliminateLine a l p = 0) :
    ∃ c : ℂ, p = a * algebraMap ℂ A c := by
  apply proportional_of_jets p a ha
  intro d _
  obtain ⟨x,l,hl,hf,hs⟩ := hd d
  have e := h l hl
  rw [eliminate_apply,sub_eq_zero] at e
  rw [hs,hf,hf,hs,mul_comm,← map_mul,e,map_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceEnoughDirections


section SourceJetRigidity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {A X : Type} [CommRing A] [Algebra ℂ A] (ev : X → A →ₐ[ℂ] ℂ)

variable {ev} {R : X → X → Prop}

theorem EnoughDirections.rigidity [IsDomain A] [Algebra.FiniteType ℂ A]
    (hd : EnoughDirections ev R) (det : ∀ p : A, (∀ x, ev x p = 0) → p = 0)
    (hr : ∀ x, R x x) (n : ℕ) (f : X → A) (h : Separated ev n f)
    (hz : ∀ y x, R x y → ev x (f y) = 0) : ∀ y, f y = 0 := by
  induction n generalizing f with
  | zero =>
    cases h
    exact fun _ => rfl
  | succ n ih =>
    cases h with
    | @step _ g a b hg =>
      by_cases ha : a = 0
      · simp only [ha,smul_zero,zero_add] at hz ⊢
        exact ih g hg hz
      apply (Separated.step a b hg).pointwise_zero det a ha (fun y => hz y y (hr y))
      intro y
      apply hd.ratio _ _ ha
      intro l hl
      have k (z : X) : eliminateLine a l (ev z b • a + g z) = eliminateLine a l (g z) := by
        rw [map_add,map_smul,show eliminateLine a l a = 0 by
          rw [eliminate_apply,mul_comm,sub_self],smul_zero,zero_add]
      rw [k]
      apply ih _ (hg.applyLinear (eliminateLine a l)) _ y
      intro w x hx
      rw [← k]
      exact hl.eliminate a w _ (hz w) x hx

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceJetRigidity


section SourcePrincipalOpenGeneration
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {m : ℕ} {K : Type} [Field K]

def leftSlots (a : MatGroup m K) (i : MatrixSlot m) : Reg m K :=
  if i.1 then ∑ j, C (a.val i.2.1 j) * X (true,j,i.2.2)
  else ∑ j, X (false,i.2.1,j) * C ((a⁻¹).val j i.2.2)

theorem eval_leftSlots (a x : MatGroup m K) (i : MatrixSlot m) :
    eval (entriesInv x) (leftSlots a i) = entriesInv (a*x) i := by
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [entriesInv,leftSlots,Matrix.mul_apply]

theorem eval_leftShift (a x : MatGroup m K) (p : Reg m K) :
    eval (entriesInv x) (bind₁ (leftSlots a) p) = eval (entriesInv (a*x)) p := by
  have h := aeval_bind₁ (entriesInv x) (leftSlots a) p
  simpa only [aeval_eq_eval,eval_leftSlots] using h

theorem open_quotients {J : Subgroup (MatGroup m K)} (hj : ZIrreducible J)
    (p : Reg m K) (hp : ∃ y ∈ J, eval (entriesInv y) p ≠ 0) (a : MatGroup m K) (ha : a ∈ J) :
    ∃ x ∈ J, ∃ y ∈ J, eval (entriesInv x) p ≠ 0 ∧ eval (entriesInv y) p ≠ 0 ∧ a = x*y⁻¹ := by
  have hq : ∃ y ∈ J, eval (entriesInv y) (bind₁ (leftSlots a) p) ≠ 0 := by
    obtain ⟨y,hy,e⟩ := hp
    exact ⟨a⁻¹*y,J.mul_mem (J.inv_mem ha) hy,by rw [eval_leftShift,mul_inv_cancel_left]; exact e⟩
  obtain ⟨y,hy,ey,ex⟩ := hj p _ hp hq
  rw [eval_leftShift] at ex
  exact ⟨a*y,J.mul_mem ha hy,y,hy,ex,ey,(mul_inv_cancel_right _ _).symm⟩

theorem generate_of_open {J L : Subgroup (MatGroup m K)} (hj : ZIrreducible J)
    (p : Reg m K) (hp : ∃ y ∈ J, eval (entriesInv y) p ≠ 0)
    (h : ∀ x ∈ J, eval (entriesInv x) p ≠ 0 → x ∈ L) : J ≤ L := by
  intro a ha
  obtain ⟨x,hx,y,hy,ex,ey,e⟩ := open_quotients hj p hp a ha
  rw [e]
  exact L.mul_mem (h x hx ex) (L.inv_mem (h y hy ey))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePrincipalOpenGeneration


section SourcePointPatch
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum
variable {K A S : Type} [Field K] [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] [Algebra.FiniteType K S]

theorem point_patch [IsAlgClosed K] [IsNoetherianRing A] [IsDomain S] (f : A →ₐ[K] S) :
    ∃ p : A, f p ≠ 0 ∧ ∀ y : A →ₐ[K] K, RingHom.ker f ≤ RingHom.ker y →
      y p ≠ 0 → ∃ g : S →ₐ[K] K, g.comp f = y := by
  obtain ⟨p,hp,h⟩ := prime_patch f
  refine ⟨p,hp,?_⟩
  intro y hy he
  obtain ⟨z,hz⟩ := h ⟨RingHom.ker y,RingHom.ker_isPrime y⟩ hy he
  obtain ⟨g,hg⟩ := point_over_prime (K := K) z
  refine ⟨g,?_⟩
  have k : RingHom.ker y = Ideal.comap f.toRingHom z.asIdeal :=
    congrArg PrimeSpectrum.asIdeal hz.symm
  ext x
  have e : x - algebraMap K A (y x) ∈ RingHom.ker y := by
    rw [RingHom.mem_ker,map_sub,y.commutes,show algebraMap K K (y x) = y x from rfl,sub_self]
  rw [k] at e
  have a : g (f (x - algebraMap K A (y x))) = 0 := hg e
  simpa only [map_sub,f.commutes,g.commutes,show algebraMap K K (y x) = y x from rfl,sub_eq_zero,AlgHom.comp_apply] using a

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePointPatch


section SourceMatrixImageOpen
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum

open MvPolynomial
variable {K S : Type} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S]
    [Algebra.FiniteType K S] [IsDomain S] {m : ℕ}

def pointEval (x : MatGroup m K) : Reg m K →ₐ[K] K := aeval (entriesInv x)

omit [IsAlgClosed K] in
theorem pointEval_injective : Function.Injective (pointEval (K := K) (m := m)) := by
  intro x y h
  apply Units.ext
  ext i j
  have k := DFunLike.congr_fun h (X (true,i,j))
  simpa [pointEval,entriesInv] using k

theorem matrix_image_open (J : Subgroup (MatGroup m K)) (f : Reg m K →ₐ[K] S)
    (hd : ∀ p : Reg m K, (∀ g : S →ₐ[K] K, g (f p) = 0) →
      ∀ x ∈ J, eval (entriesInv x) p = 0)
    (hi : ∀ p : Reg m K, (∀ x ∈ J, eval (entriesInv x) p = 0) → f p = 0) :
    ∃ p : Reg m K, (∃ x ∈ J, eval (entriesInv x) p ≠ 0) ∧
      ∀ x ∈ J, eval (entriesInv x) p ≠ 0 → ∃ g : S →ₐ[K] K, g.comp f = pointEval x := by
  obtain ⟨p,hp,h⟩ := point_patch f
  refine ⟨p,?_,?_⟩
  · by_contra! hn
    exact hp (hi p hn)
  intro x hx he
  refine h (pointEval x) ?_ ?_
  · intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    simpa only [pointEval,aeval_eq_eval] using hd q (by simp [hq]) x hx
  · simpa only [pointEval,aeval_eq_eval] using he

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMatrixImageOpen


section SourceDetectPoints
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum

variable {K S : Type} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S]
    [Algebra.FiniteType K S] [IsDomain S]

theorem detect_points (x : S) (h : ∀ g : S →ₐ[K] K, g x = 0) : x = 0 := by
  have hj : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := K)
  obtain ⟨M,hm,e⟩ := isJacobsonRing_iff_sInf_maximal.mp hj
    (inferInstance : (⊥ : Ideal S).IsPrime)
  change x ∈ (⊥ : Ideal S)
  rw [e,Ideal.mem_sInf]
  intro I hi
  rcases hm I hi with k|rfl
  · obtain ⟨g,hg⟩ := point_over_prime (K := K) ⟨I,k.isPrime⟩
    have he : I = RingHom.ker g := k.eq_of_le (RingHom.ker_isPrime g).ne_top hg
    rw [he]
    exact h g
  · exact Submodule.mem_top

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDetectPoints


section SourceDenseFamily
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {m : ℕ}

abbrev Params (K S : Type) [Field K] [CommRing S] [Algebra K S] := S →ₐ[K] K

def RegularFamily (u : Params K S → MatGroup m K) : Prop :=
  ∀ i : MatrixSlot m, ∃ a : S, ∀ g, entriesInv (u g) i = g a

def DenseFamily (J : Subgroup (MatGroup m K)) (u : Params K S → MatGroup m K) : Prop :=
  ∀ p : Reg m K, (∀ g, eval (entriesInv (u g)) p = 0) → ∀ x ∈ J, eval (entriesInv x) p = 0

theorem regular_coordinates {u : Params K S → MatGroup m K} (h : RegularFamily u) :
    ∃ f : Reg m K →ₐ[K] S, ∀ g : Params K S, g.comp f = pointEval (u g) := by
  choose a ha using h
  refine ⟨aeval a,?_⟩
  intro g
  ext i
  simp only [AlgHom.comp_apply,pointEval,aeval_X,ha]

variable [IsAlgClosed K] [Algebra.FiniteType K S] [IsDomain S]

theorem dense_family_open {J : Subgroup (MatGroup m K)} {u : Params K S → MatGroup m K}
    (hr : RegularFamily u) (hi : ∀ g, u g ∈ J) (hd : DenseFamily J u) :
    ∃ p : Reg m K, (∃ x ∈ J, eval (entriesInv x) p ≠ 0) ∧
      ∀ x ∈ J, eval (entriesInv x) p ≠ 0 → ∃ g, u g = x := by
  obtain ⟨f,hf⟩ := regular_coordinates hr
  have e (g : Params K S) (p : Reg m K) :
      g (f p) = eval (entriesInv (u g)) p := by
    simpa only [AlgHom.comp_apply,pointEval,aeval_eq_eval] using DFunLike.congr_fun (hf g) p
  obtain ⟨p,hp,h⟩ := matrix_image_open J f
    (fun q hq => hd q (fun g => (e g q).symm.trans (hq g)))
    (fun q hq => detect_points (K := K) _ (fun g => (e g q).trans (hq _ (hi g))))
  refine ⟨p,hp,?_⟩
  intro x hx he
  obtain ⟨g,hg⟩ := h x hx he
  exact ⟨g,pointEval_injective ((hf g).symm.trans hg)⟩

theorem dense_family_quotients {J : Subgroup (MatGroup m K)} (hj : ZIrreducible J)
    {u : Params K S → MatGroup m K} (hr : RegularFamily u) (hi : ∀ g, u g ∈ J)
    (hd : DenseFamily J u) (x : MatGroup m K) (hx : x ∈ J) :
    ∃ a b, x = u a * (u b)⁻¹ := by
  obtain ⟨p,hp,h⟩ := dense_family_open hr hi hd
  obtain ⟨y,hy,z,hz,ey,ez,e⟩ := open_quotients hj p hp x hx
  obtain ⟨a,rfl⟩ := h y hy ey
  obtain ⟨b,rfl⟩ := h z hz ez
  exact ⟨a,b,e⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDenseFamily


section SourceRegularFamilies
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {m : ℕ}

variable {u v : Params K S → MatGroup m K}

theorem regular_entry (h : RegularFamily u) (i j : Fin m) :
    ∃ a : S, ∀ g, (u g).val i j = g a := h (true,i,j)

theorem regular_inv (h : RegularFamily u) : RegularFamily (fun g => (u g)⁻¹) := by
  rintro ⟨b,i,j⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,inv_inv] using regular_entry h i j
  · exact h (false,i,j)

theorem regular_mul_entry (hu : RegularFamily u) (hv : RegularFamily v) (i j : Fin m) :
    ∃ a : S, ∀ g, (u g * v g).val i j = g a := by
  choose x hx using regular_entry hu i
  choose y hy using fun k => regular_entry hv k j
  refine ⟨∑ k, x k * y k,?_⟩
  intro g
  simp only [Units.val_mul,Matrix.mul_apply,hx,hy,map_sum,map_mul]

theorem regular_mul (hu : RegularFamily u) (hv : RegularFamily v) :
    RegularFamily (fun g => u g * v g) := by
  rintro ⟨b,i,j⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,mul_inv_rev] using
      regular_mul_entry (regular_inv hv) (regular_inv hu) i j
  · exact regular_mul_entry hu hv i j

theorem regular_constant (x : MatGroup m K) : RegularFamily (S := S) (fun _ => x) := by
  intro i
  exact ⟨algebraMap K S (entriesInv x i),fun g => (g.commutes _).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRegularFamilies


section SourceRegularRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {m : ℕ}

variable {r : ℕ} {J L : Subgroup (GLPoints m K)} {T : TorusChart r J}
  {b : Weight r} {u : K → GLPoints m K}

theorem regular_root_entry (h : RootMap T L b u) (a : S) (i j : Fin m) :
    ∃ c : S, ∀ g : Params K S, (u (g a)).val i j = g c := by
  obtain ⟨p,hp⟩ := h.2.2.2.2.1 i j
  refine ⟨Polynomial.aeval a p,?_⟩
  intro g
  rw [hp,← Polynomial.aeval_algHom_apply,Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id]

theorem regular_root (h : RootMap T L b u) (a : S) :
    RegularFamily (fun g : Params K S => u (g a)) := by
  rintro ⟨d,i,j⟩
  cases d
  · have e (x : K) : (u x)⁻¹ = u (-x) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← h.2.2.1,add_neg_cancel,h.2.1]
    simpa only [entriesInv,Bool.false_eq_true,ite_false,e,map_neg] using regular_root_entry h (-a) i j
  · exact regular_root_entry h a i j

def torusParam (t : Fin r → Sˣ) (g : Params K S) : SplitPoints r K :=
  fun i => Units.map g.toMonoidHom (t i)

theorem weight_param (t : Fin r → Sˣ) (g : Params K S) (a : Weight r) :
    (wtEval a (torusParam t g) : K) = g ((∏ i, t i ^ a i : Sˣ) : S) := by
  have e := map_prod (Units.map g.toMonoidHom) (fun i => t i ^ a i) Finset.univ
  simp only [map_zpow] at e
  exact congrArg Units.val e.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRegularRoot


section SourceRegularTorus
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {m : ℕ}

variable {r : ℕ} {J : Subgroup (GLPoints m K)} (T : TorusChart r J)

theorem regular_torus_entry (t : Fin r → Sˣ) (i j : Fin m) :
    ∃ c : S, ∀ g : Params K S, (T.t (torusParam t g)).val i j = g c := by
  obtain ⟨s,c,h⟩ := T.regular i j
  refine ⟨∑ a ∈ s, algebraMap K S (c a) * ((∏ l, t l ^ a l : Sˣ) : S),?_⟩
  intro g
  dsimp only at h
  rw [h,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul,g.commutes,weight_param]
  rfl

theorem regular_torus (t : Fin r → Sˣ) :
    RegularFamily (fun g : Params K S => T.t (torusParam t g)) := by
  rintro ⟨d,i,j⟩
  cases d
  · have e (g : Params K S) : (T.t (torusParam t g))⁻¹ = T.t (torusParam t⁻¹ g) := by
      rw [← map_inv]
      congr 1
    simpa only [entriesInv,Bool.false_eq_true,ite_false,e] using regular_torus_entry T t⁻¹ i j
  · exact regular_torus_entry T t i j

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRegularTorus


section SourceRankOneBound
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix MvPolynomial
variable {m : ℕ}

theorem zclosed_complex {H : Subgroup (MatGroup m ℂ)} (h : ZClosed H) :
    IsClosed (H : Set (MatGroup m ℂ)) := by
  have hc : Continuous (entriesInv (K := ℂ) (n := m)) := by
    apply continuous_pi
    rintro ⟨b,i,j⟩
    cases b <;> simp only [entriesInv,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  apply isClosed_of_closure_subset
  intro x hx
  apply h x
  intro p hp
  exact closure_minimal (show (H : Set (MatGroup m ℂ)) ⊆
      {y | eval (entriesInv y) p = 0} from fun y hy => hp y hy)
    (isClosed_eq ((MvPolynomial.continuous_eval p).comp hc) continuous_const) hx

theorem compact_bound (S : Subgroup (MatGroup m ℂ)) (R : ℝ)
    (h : ∀ g ∈ S, ∀ i j, ‖g.val i j‖ ≤ R) :
    CompactSpace S.topologicalClosure := by
  let K : Set (Matrix (Fin m) (Fin m) ℂ) := {M | ∀ i j, M i j ∈ Metric.closedBall 0 R}
  have hk : IsCompact K := isCompact_pi_infinite (fun _ =>
    isCompact_pi_infinite (fun _ => isCompact_closedBall (0 : ℂ) R))
  have hm (g : MatGroup m ℂ) (hg : g ∈ S) : g.val ∈ K :=
    fun i j => by simpa [Metric.mem_closedBall] using h g hg i j
  have hp := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hk.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hk))
  apply isCompact_iff_compactSpace.mp
  apply hp.of_isClosed_subset S.isClosed_topologicalClosure
  exact closure_minimal (fun g hg => ⟨hm g hg,hm g⁻¹ (S.inv_mem hg)⟩) hp.isClosed

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneBound


section SourceRankOneFactor
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
abbrev RankOne := SpecialLinearGroup (Fin 2) ℂ

def turnA : RankOne :=
  ⟨!![3/5,-4/5;4/5,3/5], by norm_num [det_fin_two]⟩

def turnB : RankOne :=
  ⟨!![4/5,3/5;-3/5,4/5], by norm_num [det_fin_two]⟩

def stretch : RankOne :=
  ⟨!![3/4,0;0,4/3], by norm_num [det_fin_two]⟩

def upper (x : ℂ) : RankOne :=
  ⟨!![1,x;0,1], by simp [det_fin_two]⟩

theorem upper_factor : turnA * stretch * turnB = upper (-7/12) := by
  apply Subtype.ext
  change (turnA.val * stretch.val) * turnB.val = (upper _).val
  norm_num [turnA,turnB,stretch,upper,Matrix.mul_fin_two]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneFactor


section SourcePowerVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ} {u : (Module.End ℂ V)ˣ} {n : ℕ}


theorem power_velocity (h : (u.val - 1)^n = 0) :
    ∃ X, Velocity (fun t => (powerUnit h t).val) X := by
  let c := fun i : ℕ => fun z : ℂ => (descPochhammer ℂ i).eval z / (i.factorial : ℂ)
  have hd (i : ℕ) : HasDerivAt (c i) (deriv (c i) 0) 0 :=
    (((descPochhammer ℂ i).differentiableAt (x := 0)).div_const _).hasDerivAt
  refine ⟨∑ i ∈ Finset.range n, deriv (c i) 0 • (u.val - 1)^i,fun l => ?_⟩
  change HasDerivAt (fun t => l (path (u.val-1) n t)) _ _
  simp only [path,map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (hd i).mul_const _

theorem velocity_killed [Module.Finite ℂ V] (hc : RelativelyClosed J)
    (ht : TangentTraceFaithful J) (hu : u ∈ J) (h : (u.val - 1)^n = 0) (hn : 0 < n)
    {X : Module.End ℂ V} (hv : Velocity (fun t => (powerUnit h t).val) X)
    (l : Module.Dual ℂ (Module.End ℂ V)) (he : ∀ Y, Tangent J Y → l (conjMap u Y) = l Y) :
    l X = 0 := by
  obtain ⟨Z,_,hz,hl⟩ := ht.centralizer l hu he
  rw [hl X (velocity_tangent _ (power_mem hc hu h) (path_zero h) hv)]
  have hd := hv ((trace ℂ V).comp (mulLeft ℂ Z))
  change HasDerivAt (fun t => trace ℂ V (Z * path (u.val-1) n t)) _ _ at hd
  simp_rw [path_trace hz h hn] at hd
  exact hd.unique (hasDerivAt_const _ _)

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePowerVelocity


section SourceRegularUnitRead
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration LinearMap
variable {A : Type} [Ring A] [Algebra ℂ A]

def PairJet (f : ℂ → Aˣ) (X : A) : Prop :=
  f 0 = 1 ∧ Velocity (fun t => (f t).val) X ∧ Velocity (fun t => ((f t)⁻¹).val) (-X)

def RegularRead (F : Aˣ → ℂ) : Prop :=
  ∀ a : Aˣ, ∃ l : Module.Dual ℂ A, ∀ (f : ℂ → Aˣ) (X : A), PairJet f X →
    HasDerivAt (fun t => F (a * f t)) (l X) 0

theorem PairJet.conjugate {f : ℂ → Aˣ} {X : A} (hf : PairJet f X)
    (u : Aˣ) : PairJet (fun z => u * f z * u⁻¹) (conjMap u X) := by
  refine ⟨by simp [hf.1],fun l => hf.2.1 (l.comp (conjMap u)),?_⟩
  intro l
  simp only [mul_inv_rev,inv_inv,← mul_assoc,← map_neg]
  exact hf.2.2 (l.comp (conjMap u))

theorem RegularRead.poly {I : Type} (p : MvPolynomial I ℂ) (b : Aˣ → I → ℂ)
    (h : ∀ i, RegularRead (fun y => b y i)) :
    RegularRead (fun y => MvPolynomial.eval (b y) p) := by
  intro a
  choose d hd using fun i => h i a
  obtain ⟨l,hl⟩ := first_order p (b a) d
  exact ⟨l,fun f X hf => hl X (fun t => b (a * f t)) (by simp [hf.1]) (fun i => hd i f X hf)⟩

theorem RegularRead.const (c : ℂ) : RegularRead (fun _ : Aˣ => c) :=
  fun _ => ⟨0,fun _ _ _ => hasDerivAt_const _ _⟩


theorem RegularRead.direct (c : A) (l : Module.Dual ℂ A) :
    RegularRead (fun a : Aˣ => l (c * a.val)) := by
  intro a
  refine ⟨l.comp (mulLeft ℂ (c * a.val)), fun f X hf => ?_⟩
  simp only [Units.val_mul,← mul_assoc]
  exact hf.2.1 (l.comp (mulLeft ℂ (c * a.val)))

theorem RegularRead.reverse (c : A) (l : Module.Dual ℂ A) :
    RegularRead (fun a : Aˣ => l ((a⁻¹).val * c)) := by
  intro a
  let m := l.comp (mulRight ℂ ((a⁻¹).val * c))
  refine ⟨-m, fun f X hf => ?_⟩
  simp only [mul_inv_rev,Units.val_mul,mul_assoc]
  change HasDerivAt _ (-(m X)) _
  rw [← map_neg]
  exact hf.2.2 m

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceRegularUnitRead


section SourceInvariantDerivative
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ} {u : (Module.End ℂ V)ˣ} {n : ℕ}

omit [FiniteDimensional ℂ V] in
theorem power_jet (h : (u.val - 1)^n = 0) {X : Module.End ℂ V}
    (hv : Velocity (fun t => (powerUnit h t).val) X) : PairJet (powerUnit h) X := by
  refine ⟨Units.ext (path_zero h),hv,?_⟩
  have e := hv.reparam (f := fun t => -t) (by simp) (hasDerivAt_id' (0 : ℂ)).fun_neg
  simp only [neg_smul,one_smul] at e
  exact e

omit [FiniteDimensional ℂ V] in
theorem power_add (h : (u.val-1)^n = 0) (s t : ℂ) :
    powerUnit h (s+t) = powerUnit h s * powerUnit h t :=
  Units.ext (path_add h s t)

theorem shift_deriv {f : ℂ → ℂ} (s : ℂ)
    (h : HasDerivAt (fun t => f (s+t)) 0 0) : HasDerivAt f 0 s := by
  have g : HasDerivAt (fun t : ℂ => t-s) 1 s := (hasDerivAt_id' s).sub_const _
  have h' : HasDerivAt (fun t => f (s+t)) 0 ((fun t : ℂ => t-s) s) := by simpa using h
  have e := HasDerivAt.comp (h := fun t : ℂ => t-s) s h' g
  simpa [Function.comp_def,add_sub_cancel] using e

theorem invariant_deriv (hc : RelativelyClosed J) (ht : TangentTraceFaithful J)
    (hu : u ∈ J) (h : (u.val - 1)^n = 0) (hn : 0 < n)
    {F : (Module.End ℂ V)ˣ → ℂ} (hr : RegularRead F)
    (hi : ∀ a ∈ J, F (u * a * u⁻¹) = F a) (s : ℂ) :
    HasDerivAt (fun t => F (powerUnit h t)) 0 s := by
  let a := powerUnit h s
  have ca : Commute u a := by
    have e : powerUnit h 1 = u := by simpa using power_nat h 1
    have he : Commute (powerUnit h 1) (powerUnit h s) := by
      unfold Commute SemiconjBy
      rw [← power_add h,← power_add h,add_comm]
    exact e ▸ he
  obtain ⟨l,hl⟩ := hr a
  obtain ⟨X,hv⟩ := power_velocity h
  have he : l X = 0 := by
    apply velocity_killed hc ht hu h hn hv
    intro Y hy
    have hy' : PairJet (exponentialUnit Y) Y :=
      ⟨Units.ext (expLine_zero Y),expLine_velocity Y,inverse_velocity Y⟩
    apply (hl _ _ (hy'.conjugate u)).unique
    have eq : (fun t => F (a * (u * exponentialUnit Y t * u⁻¹))) =
        fun t => F (a * exponentialUnit Y t) := by
      funext t
      rw [← mul_assoc,← mul_assoc,← ca.eq,mul_assoc u a,
        hi _ (J.mul_mem (power_mem hc hu h s) (exponential_mem hc hy t))]
    rw [eq]
    exact hl _ _ hy'
  have hd := hl _ _ (power_jet h hv)
  rw [he] at hd
  apply shift_deriv s
  simp_rw [power_add h]
  exact hd

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceInvariantDerivative


section SourcePowerInvariant
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ} {u : (Module.End ℂ V)ˣ} {n : ℕ}


theorem invariant_zpow (hc : RelativelyClosed J) (ht : TangentTraceFaithful J)
    (hu : u ∈ J) (h : IsNilpotent (u.val-1))
    {F : (Module.End ℂ V)ˣ → ℂ} (hr : RegularRead F)
    (hi : ∀ a ∈ J, F (u * a * u⁻¹) = F a) (d : ℤ) :
    F (u^d) = F 1 := by
  obtain ⟨k,hk⟩ := h
  have hn : (u.val - 1)^(k+1) = 0 := by rw [pow_succ,hk,zero_mul]
  have hd := invariant_deriv hc ht hu hn (Nat.succ_pos _) hr hi
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) (d : ℂ) 0
  have hz : powerUnit hn 0 = 1 := Units.ext (path_zero hn)
  have e : powerUnit hn (d : ℂ) = u^d := by
    cases d with
    | ofNat m => simpa using power_nat hn m
    | negSucc m =>
      rw [Int.cast_negSucc,zpow_negSucc]
      apply eq_inv_of_mul_eq_one_left
      rw [← power_nat hn,Nat.cast_succ,← power_add,neg_add_cancel,hz]
  rw [← e,← hz]
  exact he

variable {A : Type} [Ring A] [Algebra ℂ A] {m : ℕ}
def edit (x : Fin m → Aˣ) (i : Fin m) (a : Aˣ) (j : Fin m) : Aˣ :=
  if j = i then x j * a else x j

theorem read_edit (p : TuplePolynomial A m) (x : Fin m → Aˣ) (i : Fin m) :
    RegularRead (fun a => tupleEval p (edit x i a)) := by
  unfold tupleEval
  apply RegularRead.poly
  rintro ⟨j,b,l⟩
  by_cases e : j = i
  · cases b
    · simpa [edit,e,mul_inv_rev] using RegularRead.reverse ((x i)⁻¹).val l
    · simpa [edit,e] using RegularRead.direct (x i).val l
  · simp [edit,e]
    exact .const _

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePowerInvariant


section SourceFiniteDifferences
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging

def differences (J : Subgroup Aˣ) (W : Submodule ℂ (regularTuples G n)) :
    Submodule ℂ (regularTuples G n) :=
  Submodule.span ℂ {z | ∃ a : G, a.val ∈ J ∧ ∃ f ∈ W, doubleShift a 1 f - f = z}

theorem diff_mono {U W : Submodule ℂ (regularTuples G n)} (h : U ≤ W) :
    differences J U ≤ differences J W := by
  apply Submodule.span_mono
  rintro _ ⟨a,ha,f,hf,rfl⟩
  exact ⟨a,ha,f,h hf,rfl⟩

theorem stable_sup {U W : Submodule ℂ (regularTuples G n)}
    (hu : DoubleStable J U) (hw : DoubleStable J W) : DoubleStable J (U ⊔ W) := by
  intro a b ha hb f hf
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf
  exact Submodule.mem_sup.mpr ⟨_,hu a b ha hb x hx,_,hw a b ha hb y hy,rfl⟩

theorem finite_differences [Module.Finite ℂ A] (z : regularTuples G n)
    (hz : z ∈ differences J ⊤) :
    ∃ W : Submodule ℂ (regularTuples G n), Module.Finite ℂ W ∧ DoubleStable J W ∧
      z ∈ differences J W := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,f,_,rfl⟩ := hz
    exact ⟨doubleSpan f,finite_doubleSpan f,stable_doubleSpan f,
      Submodule.subset_span ⟨a,ha,f,mem_doubleSpan f,rfl⟩⟩
  | zero =>
    exact ⟨doubleSpan 1,finite_doubleSpan _,stable_doubleSpan _,Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨U,hu,su,ux⟩ := hx
    obtain ⟨W,hw,sw,wy⟩ := hy
    exact ⟨U ⊔ W,inferInstance,stable_sup su sw,Submodule.add_mem _
      (diff_mono le_sup_left ux) (diff_mono le_sup_right wy)⟩
  | smul c x _ hx =>
    obtain ⟨W,hw,sw,wx⟩ := hx
    exact ⟨W,hw,sw,Submodule.smul_mem _ c wx⟩

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFiniteDifferences


section SourceConstantNotDifference
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging


theorem one_not_diff [Module.Finite ℂ A] (hd : SplitFiniteTranslations G J n) :
    (1 : regularTuples G n) ∉ differences J ⊤ := by
  intro h
  obtain ⟨W,hw,hs,hz⟩ := finite_differences _ h
  let U := Submodule.span ℂ ({1} : Set (regularTuples G n))
  have hle : differences J W ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,f,hf,rfl⟩
    exact W.sub_mem (hs a 1 ha J.one_mem f hf) hf
  have h1 : (1 : regularTuples G n) ∈ U := Submodule.subset_span (Set.mem_singleton _)
  have hu : U ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hle hz))
  have fixed (a b : G) (f : regularTuples G n) (hf : f ∈ U) : doubleShift a b f = f := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
    rfl
  obtain ⟨V,hv,dis,e⟩ := hd W hw hs U hu (fun a b _ _ f hf => (fixed a b f hf).symm ▸ hf)
  have hsub : differences J W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,f,hf,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (show f ∈ U ⊔ V by rw [e]; exact hf)
    change doubleShift a 1 x + doubleShift a 1 y - (x+y) ∈ V
    rw [fixed a 1 x hx,add_sub_add_left_eq_sub]
    exact V.sub_mem (hv a 1 ha J.one_mem y hy) hy
  exact one_ne_zero (Submodule.disjoint_def.mp dis _ h1 (hsub hz))

theorem separate_one {E : Type} [AddCommGroup E] [Module ℂ E]
    {U : Submodule ℂ E} {x : E} (h : x ∉ U) :
    ∃ l : Module.Dual ℂ E, l x = 1 ∧ ∀ y ∈ U, l y = 0 := by
  obtain ⟨f,hf,e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨(f x)⁻¹ • f,by simp [hf],fun y hy => ?_⟩
  have hv : f y ∈ Submodule.map f U := ⟨_,hy,rfl⟩
  rw [e,Submodule.mem_bot] at hv
  simp [hv]

theorem invariant_average [Module.Finite ℂ A] (hd : SplitFiniteTranslations G J n) :
    ∃ m : Module.Dual ℂ (regularTuples G n), m 1 = 1 ∧
      ∀ a : G, a.val ∈ J → ∀ f, m (doubleShift a 1 f) = m f := by
  obtain ⟨l,hl,e⟩ := separate_one (one_not_diff hd)
  refine ⟨l,hl,fun a ha f => ?_⟩
  rw [← sub_eq_zero,← map_sub]
  exact e _ (Submodule.subset_span ⟨a,ha,f,Submodule.mem_top,rfl⟩)

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceConstantNotDifference


section SourceAverageCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging


def MatrixRead (f : (Fin 1 → G) → A) : Prop :=
  ∀ l : Module.Dual ℂ A, (fun x => l (f x)) ∈ regularTuples G 1

theorem matrix_const (a : A) : MatrixRead (G := G) (fun _ => a) :=
  fun l => (regularTuples G 1).algebraMap_mem (l a)

theorem matrix_direct : MatrixRead (G := G) (fun x => (x 0).val.val) := by
  intro l
  exact ⟨MvPolynomial.X (0,true,l),funext fun x => MvPolynomial.eval_X _⟩

theorem matrix_inverse : MatrixRead (G := G) (fun x => ((x 0).val⁻¹).val) := by
  intro l
  exact ⟨MvPolynomial.X (0,false,l),funext fun x => MvPolynomial.eval_X _⟩

theorem MatrixRead.linear {f : (Fin 1 → G) → A} (hf : MatrixRead f) (P : A →ₗ[ℂ] A) :
    MatrixRead (fun x => P (f x)) := fun l => hf (l.comp P)

theorem MatrixRead.mul [Module.Finite ℂ A] {f g : (Fin 1 → G) → A}
    (hf : MatrixRead f) (hg : MatrixRead g) : MatrixRead (fun x => f x * g x) := by
  intro l
  let b := Module.finBasis ℂ A
  have e : (fun x => l (f x * g x)) = ∑ i, (fun x => b.coord i (f x)) *
      (fun x => l (b i * g x)) := by
    funext x
    rw [Finset.sum_apply]
    simpa only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,Pi.mul_apply,
      Module.Basis.coord_apply] using congrArg (fun y => l (y * g x)) (b.sum_repr (f x)).symm
  rw [e]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hf _) (hg (l.comp (LinearMap.mulLeft ℂ (b i))))

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceAverageCoordinates


section SourceAverageProjection
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging



open Integration

def averagedRead [Module.Finite ℂ A] (G : Subgroup Aˣ) (P : A →ₗ[ℂ] A)
    (l : Module.Dual ℂ A) : A →ₗ[ℂ] regularTuples G 1 where
  toFun Y := ⟨fun x => l (conjMap (x 0).val (P (conjMap ((x 0).val⁻¹) Y))), by
    simp only [conj_apply,inv_inv]
    exact (matrix_direct.mul (((matrix_inverse.mul (matrix_const Y)).mul matrix_direct).linear P)).mul
      matrix_inverse l⟩
  map_add' := by
    intro X Y
    apply Subtype.ext
    funext x
    simp
  map_smul' := by
    intro c X
    apply Subtype.ext
    funext x
    simp

theorem lin_projection {E : Type} [AddCommGroup E] [Module ℂ E] (L : Submodule ℂ E) :
    ∃ P : E →ₗ[ℂ] E, (∀ x, P x ∈ L) ∧ ∀ x ∈ L, P x = x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective L.subtype (LinearMap.ker_eq_bot.mpr L.injective_subtype)
  refine ⟨L.subtype.comp g,fun x => (g x).property,fun x hx => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hg (⟨x,hx⟩ : L))

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceAverageProjection


section SourceExtendFixed
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging



open Integration


theorem extend_fixed [Module.Finite ℂ A] (hd : SplitFiniteTranslations G J 1)
    (L : Submodule ℂ A) (hs : ∀ g : G, ∀ x ∈ L, conjMap g.val x ∈ L)
    (l : Module.Dual ℂ A) (u : G) (hu : u.val ∈ J)
    (hl : ∀ Y ∈ L, l (conjMap u.val Y) = l Y) :
    ∃ m : Module.Dual ℂ A, (∀ Y ∈ L, m Y = l Y) ∧ ∀ Y, m (conjMap u.val Y) = m Y := by
  obtain ⟨P,hP,hfix⟩ := lin_projection L
  obtain ⟨b,hb,hinv⟩ := invariant_average hd
  let T := averagedRead G P l
  refine ⟨b.comp T,?_,?_⟩
  · intro Y hy
    have he : T Y = (l Y) • 1 := by
      apply Subtype.ext
      funext x
      change l (conjMap (x 0).val (P (conjMap ((x 0).val⁻¹) Y))) = l Y * 1
      rw [hfix (conjMap ((x 0).val⁻¹) Y) (hs (x 0)⁻¹ Y hy),Integration.conj_mul,mul_inv_cancel,mul_one]
      simp [conj_apply]
    simp [he,hb]
  · intro Y
    have he : doubleShift u 1 (T (conjMap u.val Y)) = T Y := by
      apply Subtype.ext
      funext x
      change l (conjMap (u * x 0 * 1).val (P (conjMap ((u * x 0 * 1).val⁻¹)
        (conjMap u.val Y)))) = l (conjMap (x 0).val (P (conjMap ((x 0).val⁻¹) Y)))
      rw [mul_one,Subgroup.coe_mul,mul_inv_rev,Integration.conj_mul,mul_assoc,inv_mul_cancel,
        mul_one,← Integration.conj_mul,hl _ (hs (x 0) _ (hP _))]
    exact (hinv u hu _).symm.trans (congrArg b he)

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceExtendFixed


section SourceFullTraceDual
namespace ResearchSupport.Defs.Ramanujan.C3.Averaging
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem trace_separates (X : Module.End ℂ V)
    (h : ∀ Y, trace ℂ V (X * Y) = 0) : X = 0 := by
  ext v
  change X v = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have e : X * (l.smulRight v) = l.smulRight (X v) := by ext; simp
  have hz := h (l.smulRight v)
  rw [e,trace_smulRight] at hz
  exact hz

theorem full_trace_dual (l : Module.Dual ℂ (Module.End ℂ V)) :
    ∃ X, ∀ Y, l Y = trace ℂ V (X * Y) := by
  let f : Module.End ℂ V →ₗ[ℂ] Module.Dual ℂ (Module.End ℂ V) :=
    { toFun := fun X => (trace ℂ V).comp (mulLeft ℂ X)
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp }
  have hi : Function.Injective f := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro X hx
    change f X = 0 at hx
    exact trace_separates X (fun Y => DFunLike.congr_fun hx Y)
  have hs := (injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ (Module.End ℂ V) = Module.finrank ℂ (Module.Dual ℂ (Module.End ℂ V)) by simp)).mp hi
  obtain ⟨X,hX⟩ := hs l
  exact ⟨X,fun Y => (DFunLike.congr_fun hX Y).symm⟩

theorem fixed_trace_dual (l : Module.Dual ℂ (Module.End ℂ V)) (u : (Module.End ℂ V)ˣ)
    (he : ∀ Y, l (conjMap u Y) = l Y) :
    ∃ X, Commute u.val X ∧ ∀ Y, l Y = trace ℂ V (X * Y) := by
  obtain ⟨X,hl⟩ := full_trace_dual l
  refine ⟨X,?_,hl⟩
  have e : conjMap u⁻¹ X - X = 0 := by
    apply trace_separates
    intro Y
    rw [sub_mul,map_sub,sub_eq_zero,← hl Y,← he Y,hl]
    simp only [conj_apply,inv_inv,mul_assoc]
    rw [trace_mul_comm ℂ (u⁻¹).val]
    simp only [mul_assoc]
  have a := congrArg (u.val * ·) (sub_eq_zero.mp e)
  rw [conj_apply,inv_inv,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul] at a
  exact a.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Averaging
end SourceFullTraceDual


section SourceSplitVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Averaging
noncomputable section
open Integration UniCurve LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} {u : (Module.End ℂ V)ˣ} {n : ℕ}

def NormalTangent (G J : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ g : G, ∀ Y, Tangent J Y → Tangent J (conjMap g.val Y)

theorem split_centralizer (hs : SplitFiniteTranslations G J 1)
    (hg : NormalTangent G J) (hj : J ≤ G) (hu : u ∈ J)
    (l : Module.Dual ℂ (Module.End ℂ V)) (he : ∀ Y, Tangent J Y → l (conjMap u Y) = l Y) :
    ∃ Z, Commute u.val Z ∧ ∀ Y, Tangent J Y → l Y = trace ℂ V (Z * Y) := by
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  obtain ⟨m,hm,hm'⟩ := extend_fixed hs L
    (fun g Y hy => (hL _).mpr (hg g Y ((hL _).mp hy))) l ⟨u,hj hu⟩ hu
    (fun Y hy => he _ ((hL _).mp hy))
  obtain ⟨Z,hz,hz'⟩ := fixed_trace_dual m u hm'
  exact ⟨Z,hz,fun Y hy => (hm _ ((hL _).mpr hy)).symm.trans (hz' Y)⟩

theorem split_velocity (hc : RelativelyClosed J)
    (hs : SplitFiniteTranslations G J 1) (hg : NormalTangent G J) (hj : J ≤ G) (hu : u ∈ J) (h : (u.val - 1)^n = 0) (hn : 0 < n)
    {X : Module.End ℂ V} (hv : Velocity (fun t => (powerUnit h t).val) X)
    (l : Module.Dual ℂ (Module.End ℂ V)) (he : ∀ Y, Tangent J Y → l (conjMap u Y) = l Y) :
    l X = 0 := by
  obtain ⟨Z,hz,hl⟩ := split_centralizer hs hg hj hu l he
  rw [hl X (velocity_tangent _ (power_mem hc hu h) (path_zero h) hv)]
  have hd := hv ((trace ℂ V).comp (mulLeft ℂ Z))
  change HasDerivAt (fun t => trace ℂ V (Z * path (u.val-1) n t)) _ _ at hd
  simp_rw [path_trace hz h hn] at hd
  exact hd.unique (hasDerivAt_const _ _)

end
end ResearchSupport.Defs.Ramanujan.C3.Averaging
end SourceSplitVelocity


section SourceAveragedLegs
namespace ResearchSupport.Defs.Ramanujan.C3.Averaging
noncomputable section
open Integration UniCurve
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {G J : Subgroup (Module.End ℂ V)ˣ} {u : (Module.End ℂ V)ˣ} {n : ℕ}

theorem avg_deriv (hc : RelativelyClosed J) (hs : SplitFiniteTranslations G J 1) (hg : NormalTangent G J) (hj : J ≤ G)
    (hu : u ∈ J) (h : (u.val - 1)^n = 0) (hn : 0 < n)
    {F : (Module.End ℂ V)ˣ → ℂ} (hr : RegularRead F)
    (hi : ∀ a ∈ J, F (u * a * u⁻¹) = F a) (s : ℂ) :
    HasDerivAt (fun t => F (powerUnit h t)) 0 s := by
  let a := powerUnit h s
  have ca : Commute u a := by
    have e : powerUnit h 1 = u := by simpa using power_nat h 1
    have he : Commute (powerUnit h 1) (powerUnit h s) := by
      unfold Commute SemiconjBy
      rw [← power_add h,← power_add h,add_comm]
    exact e ▸ he
  obtain ⟨l,hl⟩ := hr a
  obtain ⟨X,hv⟩ := power_velocity h
  have he : l X = 0 := by
    apply split_velocity hc hs hg hj hu h hn hv
    intro Y hy
    have hy' : PairJet (exponentialUnit Y) Y :=
      ⟨Units.ext (expLine_zero Y),expLine_velocity Y,inverse_velocity Y⟩
    apply (hl _ _ (hy'.conjugate u)).unique
    have eq : (fun t => F (a * (u * exponentialUnit Y t * u⁻¹))) =
        fun t => F (a * exponentialUnit Y t) := by
      funext t
      rw [← mul_assoc,← mul_assoc,← ca.eq,mul_assoc u a,
        hi _ (J.mul_mem (power_mem hc hu h s) (exponential_mem hc hy t))]
    rw [eq]
    exact hl _ _ hy'
  have hd := hl _ _ (power_jet h hv)
  rw [he] at hd
  apply shift_deriv s
  simp_rw [power_add h]
  exact hd

theorem avg_zpow (hc : RelativelyClosed J) (hs : SplitFiniteTranslations G J 1) (hg : NormalTangent G J) (hj : J ≤ G)
    (hu : u ∈ J) (h : IsNilpotent (u.val-1))
    {F : (Module.End ℂ V)ˣ → ℂ} (hr : RegularRead F)
    (hi : ∀ a ∈ J, F (u * a * u⁻¹) = F a) (d : ℤ) :
    F (u^d) = F 1 := by
  obtain ⟨k,hk⟩ := h
  have hn : (u.val - 1)^(k+1) = 0 := by rw [pow_succ,hk,zero_mul]
  have hd := avg_deriv hc hs hg hj hu hn (Nat.succ_pos _) hr hi
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) (d : ℂ) 0
  have hz : powerUnit hn 0 = 1 := Units.ext (path_zero hn)
  have e : powerUnit hn (d : ℂ) = u^d := by
    cases d with
    | ofNat m => simpa using power_nat hn m
    | negSucc m =>
      rw [Int.cast_negSucc,zpow_negSucc]
      apply eq_inv_of_mul_eq_one_left
      rw [← power_nat hn,Nat.cast_succ,← power_add,neg_add_cancel,hz]
  rw [← e,← hz]
  exact he

variable {Γ : Type}
theorem avg_single (hc : RelativelyClosed J) (hs : SplitFiniteTranslations G J 1) (hg : NormalTangent G J) (hj : J ≤ G)
    (hu : u ∈ J) (h : IsNilpotent (u.val-1))
    (w : ExcursionWord Γ G J) (x : Fin w.arity → (Module.End ℂ V)ˣ)
    (hx : ∀ j, x j ∈ G) (cx : ∀ j, Commute u (x j)) (i : Fin w.arity) (d : ℤ) :
    tupleEval w.test (edit x i (u^d)) = tupleEval w.test x := by
  have e : edit x i 1 = x := by ext1 j; simp [edit]
  refine (avg_zpow hc hs hg hj hu h (read_edit w.test x i) ?_ d).trans (congrArg _ e)
  intro a ha
  have he : edit x i (u*a*u⁻¹) = fun j => u * edit x i a j * u⁻¹ := by
    funext j
    by_cases hj' : j = i
    · simp [edit,hj',← mul_assoc,(cx i).eq]
    · simp [edit,hj',(cx j).eq]
  rw [he]
  apply w.invariant _ hu _ (J.inv_mem hu)
  intro j
  unfold edit
  split
  · exact G.mul_mem (hx j) (hj ha)
  · exact hx j

theorem avg_legs (hc : RelativelyClosed J) (hs : SplitFiniteTranslations G J 1) (hg : NormalTangent G J) (hj : J ≤ G)
    (hu : u ∈ J) (h : IsNilpotent (u.val-1))
    (w : ExcursionWord Γ G J) (x : Fin w.arity → (Module.End ℂ V)ˣ)
    (hx : ∀ j, x j ∈ G) (cx : ∀ j, Commute u (x j)) (d : Fin w.arity → ℤ) :
    tupleEval w.test (fun j => x j * u^(d j)) = tupleEval w.test x := by
  let y := fun (s : Finset (Fin w.arity)) j => if j ∈ s then x j * u^(d j) else x j
  suffices ∀ s, tupleEval w.test (y s) = tupleEval w.test x by simpa [y] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [y]
  | @insert i s hi ih =>
    have e : y (insert i s) = edit (y s) i (u^(d i)) := by
      funext j
      by_cases he : j = i <;> simp [y,edit,he,hi]
    rw [e,← ih]
    apply avg_single hc hs hg hj hu h w
    · intro j
      unfold y
      split
      · exact G.mul_mem (hx j) (hj (J.zpow_mem hu _))
      · exact hx j
    · intro j
      unfold y
      split
      · exact (cx j).mul_right ((Commute.refl u).zpow_right _)
      · exact cx j

end
end ResearchSupport.Defs.Ramanujan.C3.Averaging
end SourceAveragedLegs


section SourceSplitAllWords
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    {s : GlobalLabel F ℓ ι B} {p : PlaceLift v} {t : TameSystem p ℓ}
    {P : LocalWD p.frame (localDual B p)} {φ : p.weil × SL →* B.G}




theorem WDRestriction.split_words (h : WDRestriction s p t P) (hp : PureZero P)
    (hd : ∀ d ≤ 2 * Module.finrank ℂ (Module.End ℂ V), SplitFiniteTranslations B.G B.J d)
    (hu : ∀ w, Commute (frobResidual s p P).val.val (P.r w).val.val)
    (hn : Commute (frobResidual s p P).val.val P.N) :
    jointValue (J := B.J) (s.σ.comp p.toGlobal) = jointValue P.r := by
  by_cases hv' : Nontrivial (Module.End ℂ V)
  · let _ := hv'
    have hr := Module.finrank_pos (R := ℂ) (M := Module.End ℂ V)
    have ht := hd 1 (by omega)
    have hg : Averaging.NormalTangent B.G B.J :=
      fun g Y hy => Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J g.val
        (B.normal g.val g.property) Y hy
    obtain ⟨τ,he,hc,hv⟩ := h.strip_words hp _ rfl hu hn
    refine Eq.trans ?_ hv
    funext w
    unfold jointValue
    simp_rw [MonoidHom.comp_apply,he,Subgroup.coe_mul,Subgroup.coe_zpow]
    exact Averaging.avg_legs B.closed ht hg B.sub (residual_mem s p P) h.residual_unipotent w
      (fun j => (τ (w.legs j)).val) (fun j => (τ _).property)
      (fun j => congrArg Subtype.val (hc (w.legs j)).eq)
      (fun j => (p.frame.degree (w.legs j)).toAdd)

  · let _ := not_nontrivial_iff_subsingleton.mp hv'
    have e : s.σ.comp p.toGlobal = (show p.weil →* B.G from P.r) := by
      apply MonoidHom.ext
      intro w
      exact Subtype.ext (Units.ext (Subsingleton.elim _ _))
    exact congrArg (fun τ : p.weil →* B.G => jointValue (J := B.J) τ) e

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceSplitAllWords


section SourceFixedArityConjugacy
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
    {Γ : Type} [Group Γ] (σ τ : Γ →* G) [Module.Finite ℂ A]

theorem fixed_arity_conjugacy (h : J ≤ G)
    (hp : HasTuplePoints G (2 * finrank ℂ A))
    (hd : SplitFiniteTranslations G J (2 * finrank ℂ A))
    (hs : ClosedSpanningTuples σ J) (ht : ClosedSpanningTuples τ J)
    (he : ∀ w : ExcursionWord Γ G J, w.arity = 2 * finrank ℂ A →
      jointValue σ w = jointValue τ w) :
    ∃ a : G, a.val ∈ J ∧ ∀ w, a * σ w * a⁻¹ = τ w := by
  obtain ⟨n,t,hn,hσ,hτ,hf⟩ := finite_transport_test σ τ
  let N := 2 * finrank ℂ A
  let r : Fin N → Γ := fun i => if hi : i.val < n then t ⟨i.val,hi⟩ else 1
  have hr (i : Fin n) : r (Fin.castLE hn i) = t i := by simp [r,i.isLt]
  have inc (f : Γ → A) : span ℂ (Set.range fun i => f (t i)) ≤
      span ℂ (Set.range fun i => f (r i)) := by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castLE hn i,congrArg f (hr i)⟩
  have hy : τ ∘ r ∈ doubleOrbit J (σ ∘ r) := by
    by_contra hc
    obtain ⟨f,hx,hy⟩ := finite_invariant_separator hp hd
      (hs N le_rfl r (fun x => inc (fun w => (σ w).val.val) (hσ x)))
      (ht N le_rfl r (fun x => inc (fun w => (τ w).val.val) (hτ x))) hc
    have e := he (wordOfTest h f r) rfl
    rw [wordOfTest_value,wordOfTest_value] at e
    exact zero_ne_one (hx.symm.trans (e.trans hy))
  obtain ⟨a,b,ha,_,hab⟩ := hy
  refine ⟨a,ha,fun w => Subtype.ext ((hf a.val b.val ?_).2 w)⟩
  intro i
  rw [← hr i]
  exact congrArg Subtype.val (hab (Fin.castLE hn i))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFixedArityConjugacy


section SourceInducedSmooth
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace LeviDecomposition
variable (D : LeviDecomposition A) (σ : D.L →* Module.End ℂ V) (δ : D.P →* ℂˣ)

def inducedSmooth : SmoothModule A where
  V := D.inductionSpace σ δ
  π := D.normalizedInduction σ δ
  smooth := by
    intro f
    obtain ⟨_,K,hK,hf⟩ := f.property
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change D.normalizedInduction σ δ a f = f at ha
    apply Filter.mem_of_superset ((hK.preimage (continuous_const.mul continuous_id :
      Continuous (fun x : A => a⁻¹ * x))).mem_nhds (x := a) (by simp))
    intro x hx
    have e : D.normalizedInduction σ δ (a⁻¹*x) f = f :=
      Subtype.ext (funext (hf _ hx))
    change D.normalizedInduction σ δ x f = f
    calc
      _ = D.normalizedInduction σ δ (a * (a⁻¹*x)) f := by rw [mul_inv_cancel_left]
      _ = f := by rw [map_mul,mul_apply_eq_comp,e,ha]

theorem scalar_at_one (b : BernsteinOperator A) (c : ℂ)
    (h : ∀ f : D.inductionSpace σ δ, (show D.inductionSpace σ δ from
      b.op (D.inducedSmooth σ δ) f).val 1 = c • f.val 1) (f : D.inductionSpace σ δ) :
    b.op (D.inducedSmooth σ δ) f = c • f := by
  apply Subtype.ext
  funext a
  have e := h (D.normalizedInduction σ δ a f)
  have g := b.equivariant (D.inducedSmooth σ δ) a f
  change b.op (D.inducedSmooth σ δ) (D.normalizedInduction σ δ a f) = _ at g
  rw [g] at e
  change (show D.inductionSpace σ δ from b.op (D.inducedSmooth σ δ) f).val (1*a) = c • f.val (1*a) at e
  rw [one_mul] at e
  exact e

end LeviDecomposition
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceInducedSmooth


section SourceCentralWord
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    {L B : DualFrame W V} {D : WeilFrame W}

def FrameInclusion.restrictWord (h : FrameInclusion L B)
    (w : ExcursionWord W B.G B.J) : ExcursionWord W L.G L.J where
  arity := w.arity
  legs := w.legs
  test := w.test
  invariant a ha b hb x hx := w.invariant a (h.connected ha) b (h.connected hb) x
    (fun i => h.group (hx i))

theorem FrameInclusion.restrict_value (h : FrameInclusion L B)
    (w : ExcursionWord W B.G B.J) (P : LocalWD D L) :
    jointValue P.r (h.restrictWord w) = jointValue (h.push P).r w := rfl

variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
def leftTuple (a : Fin n → Aˣ) (p : TuplePolynomial A n) : TuplePolynomial A n :=
  rename (fun i => (i.1,i.2.1,i.2.2.comp (if i.2.1 then LinearMap.mulLeft ℂ (a i.1).val
    else LinearMap.mulRight ℂ ((a i.1)⁻¹).val))) p

theorem read_leftTuple (a x : Fin n → Aˣ) (p : TuplePolynomial A n) :
    tupleEval (leftTuple a p) x = tupleEval p (fun j => a j * x j) := by
  unfold tupleEval leftTuple
  rw [eval_rename]
  congr 2
  funext i
  obtain ⟨j,b,l⟩ := i
  cases b <;> simp [mul_inv_rev]

def centralWord {G J : Subgroup Aˣ} (a : W → Aˣ) (ha : ∀ w, a w ∈ G)
    (hc : ∀ w, ∀ g ∈ J, Commute (a w) g)
    (w : ExcursionWord W G J) : ExcursionWord W G J where
  arity := w.arity
  legs := w.legs
  test := leftTuple (a ∘ w.legs) w.test
  invariant := by
    intro g hg b hb x hx
    rw [read_leftTuple,read_leftTuple]
    have e : (fun j => (a ∘ w.legs) j * (g * x j * b)) =
        fun j => g * ((a ∘ w.legs) j * x j) * b := by
      funext j
      simp only [Function.comp_apply,← mul_assoc,(hc _ _ hg).eq]
    rw [e]
    exact w.invariant g hg b hb _ (fun j => G.mul_mem (ha _) (hx j))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceCentralWord


section SourceInductionAtOne
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]

namespace LeviDecomposition
variable (D : LeviDecomposition A) (σ : D.L →* Module.End ℂ V)
    (b : BernsteinOperator A) (T : Module.End ℂ V)

def induction_at_one : Prop :=
  ∀ δ, D.HalfModulus δ → ∀ f : D.inductionSpace σ δ,
    (show D.inductionSpace σ δ from b.op (D.inducedSmooth σ δ) f).val 1 = T (f.val 1)

theorem sub_scalar (h : D.induction_at_one σ b T) {c : ℂ} (hc : ∀ y, T y = c • y)
    (ρ : A →* Module.End ℂ X) (hs : ∀ x, IsOpen {a | ρ a x = x})
    (δ : D.P →* ℂˣ) (hδ : D.HalfModulus δ)
    (j : X →ₗ[ℂ] D.inductionSpace σ δ) (hj : Function.Injective j)
    (he : ∀ a x, j (ρ a x) = D.normalizedInduction σ δ a (j x)) (x : X) :
    b.op { V := X, π := ρ, smooth := hs } x = c • x := by
  let Z : SmoothModule A := { V := X, π := ρ, smooth := hs }
  apply hj
  exact (b.naturality Z (D.inducedSmooth σ δ) j he x).trans
    ((D.scalar_at_one σ δ b c (fun f => (h δ hδ f).trans (hc _)) (j x)).trans
      (map_smul j c x).symm)

theorem quot_scalar (h : D.induction_at_one σ b T) {c : ℂ} (hc : ∀ y, T y = c • y)
    (ρ : A →* Module.End ℂ X) (hs : ∀ x, IsOpen {a | ρ a x = x})
    (δ : D.P →* ℂˣ) (hδ : D.HalfModulus δ)
    (q : D.inductionSpace σ δ →ₗ[ℂ] X) (hq : Function.Surjective q)
    (he : ∀ a f, q (D.normalizedInduction σ δ a f) = ρ a (q f)) (x : X) :
    b.op { V := X, π := ρ, smooth := hs } x = c • x := by
  let Z : SmoothModule A := { V := X, π := ρ, smooth := hs }
  obtain ⟨f,rfl⟩ := hq x
  have e := D.scalar_at_one σ δ b c (fun f => (h δ hδ f).trans (hc _)) f
  exact (b.naturality (D.inducedSmooth σ δ) Z q he f).symm.trans
    ((congrArg q e).trans (map_smul q c f))

end LeviDecomposition
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceInductionAtOne


section SourceExponentWord
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S R : StandardLevi (G.group.localPoints v) r}
  {L : DualLeviAt C p S} {K : DualLeviAt C p R}

abbrev WordCenter (p : PlaceLift v) (B : MatrixFrame F m) (G : QuasiSplitModel F n) :=
  ExcursionWord p.weil B.G B.J → BernsteinOperator (G.group.localPoints v)

def CentralExponent (L : DualLeviAt C p S) (e : RealExponent S) : Prop :=
  ∀ g ∈ L.frame.J, Commute (exponentElement e D p) g

def exponentWord (e : RealExponent S) (he : CentralExponent L e)
    (b : ExcursionWord p.weil B.G B.J) :=
  centralWord (fun w => exponentElement e D p ^ (p.frame.degree w).toAdd)
    (fun _ => L.frame.sub (L.frame.J.zpow_mem (exponent_mem L e) _))
    (fun _ g hg => (he g hg).zpow_left _) (L.inc.restrictWord b)

theorem exponentWord_value (e : RealExponent S) (he : CentralExponent L e)
    (b : ExcursionWord p.weil B.G B.J) (P Q : LocalWD p.frame L.frame)
    (ht : IsRealParameterTwist L e P Q) :
    jointValue P.r (exponentWord e he b) = jointValue (L.inc.push Q).r b := by
  unfold jointValue exponentWord centralWord
  dsimp only
  rw [read_leftTuple]
  change tupleEval b.test (fun i => exponentElement e D p ^ (p.frame.degree (b.legs i)).toAdd *
    (P.r (b.legs i)).val) = tupleEval b.test (fun i => (Q.r (b.legs i)).val)
  simp_rw [ht.2]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceExponentWord


section SourceLeviWordLaws
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S R : StandardLevi (G.group.localPoints v) r}
  {L : DualLeviAt C p S} {K : DualLeviAt C p R}


def unitaryModule {A : Type} [Group A] [TopologicalSpace A]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {π : A →* Module.End ℂ V} (h : SmoothAdmissibleUnitary π) : SmoothModule A :=
  { V := V, π := π, smooth := h.2.1 }

structure LeviWordLaws (legs : LeviLegFamily C p) (o : NormalizedOrders F)
    (T : WordCenter p B G) : Prop where
  central : ∀ {S : StandardLevi (G.group.localPoints v) r} (L : DualLeviAt C p S)
    (e : RealExponent S), CentralExponent L e
  inner : ∀ {S R : StandardLevi (G.group.localPoints v) r}
    {L : DualLeviAt C p S} {K : DualLeviAt C p R} (N : NestedLevi L K)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* Module.End ℂ X) (h : SquareIntegrableModCenter τ)
    (b : ExcursionWord p.weil L.frame.G L.frame.J),
    N.lower.induction_at_one (τ.comp N.forget) ((legs S L).center b)
      (((legs R K).center (N.inc.restrictWord b)).op (unitaryModule h.1))
  outer : ∀ {S : StandardLevi (G.group.localPoints v) r}
    (L : DualLeviAt C p S) (e : RealExponent S), e.dominant →
    ∀ (χ : S.analytic.L →* ℂˣ),
    e.represents (Nat.card (IsLocalRing.ResidueField v.val)) (o.ord v) χ →
    ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (σ : S.analytic.L →* Module.End ℂ W) (h : TemperedUnitary σ)
    (b : ExcursionWord p.weil B.G B.J),
    S.analytic.induction_at_one (twistAction σ χ) (T b)
      (((legs S L).center (exponentWord e (central L e) b)).op (unitaryModule h.1))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLeviWordLaws


section SourceLeviScalarDescent
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S R : StandardLevi (G.group.localPoints v) r}
  {L : DualLeviAt C p S} {K : DualLeviAt C p R}



variable {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {T : WordCenter p B G}
  {V W X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {N : NestedLevi L K} {π : G.group.localPoints v →* Module.End ℂ V}
  {σ : S.analytic.L →* Module.End ℂ W} {τ : R.analytic.L →* Module.End ℂ X}
  {P : LocalWD p.frame K.frame} {Q : LocalWD p.frame (localDual B p)}

theorem LeviWordLaws.inner_scalar (laws : LeviWordLaws legs o T)
    (h : TemperedDatum N σ τ (legs R K).center P) (hσ : SmoothAdmissibleUnitary σ) :
    LocalWordTest (legs S L).center (unitaryModule hσ) (N.inc.push P) := by
  obtain ⟨⟨_,_,δ,hδ,j,hj,he⟩,hτ,_,ht⟩ := h
  intro b x
  exact N.lower.sub_scalar (τ.comp N.forget) _ _ (laws.inner N τ hτ b)
    (fun y => ht (N.inc.restrictWord b) y) σ hσ.2.1 δ hδ j hj he x

theorem LeviWordLaws.standard_scalar (laws : LeviWordLaws legs o T)
    {e : RealExponent S} (h : StandardDatum N π σ τ (legs R K).center P o e Q)
    (hπ : SmoothAdmissibleUnitary π) : LocalWordTest T (unitaryModule hπ) Q := by
  obtain ⟨h0,⟨he,χ,hχ,_,_,hσ,δ,hδ,q,hq,hq'⟩,Z,hZ,hm⟩ := h
  apply (words_conjugate T (unitaryModule hπ) hm).mp
  intro b x
  refine Eq.trans ?_ (congrArg (fun c : ℂ => c • (show V from x))
    (exponentWord_value e (laws.central L e) b (N.inc.push P) Z hZ))
  exact S.analytic.quot_scalar (twistAction σ χ) _ _ (laws.outer L e he χ hχ σ hσ b)
    (fun y => laws.inner_scalar h0 hσ.1 (exponentWord e (laws.central L e) b) y) π hπ.2.1 δ hδ q hq hq' x

theorem LocalInductionGraph.word_test (laws : LeviWordLaws legs o T)
    (h : LocalInductionGraph legs o π Q) (hπ : SmoothAdmissibleUnitary π) :
    LocalWordTest T (unitaryModule hπ) Q := by
  obtain ⟨S,R,L,K,N,e,W',X',_,_,_,_,σ',τ',P',h'⟩ := h
  exact laws.standard_scalar h' hπ

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLeviScalarDescent


section SourceUnitExponentZero
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section

theorem unit_exponent_zero {K : Type} [Field K] [Infinite K] (n : ℤ)
    (h : ∀ z : Kˣ, z ^ n = 1) : n = 0 := by
  by_contra hn
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  let f : Kˣ → rootsOfUnity n.natAbs K := fun z =>
    ⟨z,(mem_rootsOfUnity _ _).mpr (pow_natAbs_eq_one.mpr (h z))⟩
  have hi : Function.Injective f := fun _ _ e => congrArg Subtype.val e
  have := Finite.of_injective f hi
  have hf := (Set.finite_range (fun z : Kˣ => z.val)).insert 0
  apply Set.infinite_univ (α := K)
  apply hf.subset
  intro x _
  by_cases hx : x = 0
  · exact Or.inl hx
  exact Or.inr ⟨Units.mk0 x hx,rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceUnitExponentZero


section SourceDegreeCoroot
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (v : Ramanujan.Place F)

theorem DualDegreeData.coroot_pair (a b : Weight r) (hab : CorootOf D.source a b)
    (i : Fin d.d) : pairing (d.a i) b = 0 := by
  obtain ⟨hp,g,hg,hr⟩ := hab
  suffices 2 * pairing (d.a i) b = 0 by omega
  apply unit_exponent_zero (K := AlgebraicClosure F)
  intro z
  let t := coEval b z
  have et : t * coEval b (wtEval a t)⁻¹ = coEval b z⁻¹ := by
    unfold t
    rw [eval_pair,hp]
    funext j
    simp only [Pi.mul_apply,coEval,← mul_zpow]
    congr 1
    group
  let l : G.group.geom := ⟨D.source.t t,D.source.inside ⟨_,rfl⟩⟩
  let y : G.group.geom := ⟨D.source.t (coEval b z⁻¹),D.source.inside ⟨_,rfl⟩⟩
  let g' : G.group.geom := ⟨g,hg⟩
  have ey : g' * l * g'⁻¹ = y := Subtype.ext ((hr t).trans (congrArg D.source.t et))
  let χ := (d.c i).χ (AlgebraicClosure F)
  have eq : χ y = χ l := by rw [← ey,map_mul,map_mul,map_inv,mul_comm (χ g'),mul_inv_cancel_right]
  have ep : z⁻¹ ^ pairing (d.a i) b = z ^ pairing (d.a i) b := by
    rw [← eval_pair,← eval_pair,← d.restricts,← d.restricts]
    exact eq
  rw [inv_zpow] at ep
  rw [two_mul,zpow_add]
  exact inv_eq_iff_mul_eq_one.mp ep

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeCoroot


section SourceDegreePin
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (v : Ramanujan.Place F)

theorem DualDegreeData.simple_value (b : Weight r) (hb : SimpleWeight D.target D.borel b) :
    wtEval b (∏ i, coEval (d.a i) (d.z i)) = 1 := by
  obtain ⟨a,ha⟩ := D.hasDualCoroot b hb
  have hc := ((D.reversed a b).mpr ⟨hb,ha⟩).2
  let w : SplitPoints r ℂ →* ℂˣ := {
    toFun := wtEval b
    map_one' := by simp [wtEval]
    map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib] }
  change w (∏ i, _) = 1
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  change wtEval b (coEval (d.a i) _) = 1
  rw [eval_pair,pairing_comm,d.coroot_pair a b hc i,zpow_zero]

theorem DualDegreeData.pin_commute (C : PinnedAction D) (b : Weight r)
    (hb : SimpleWeight D.target D.borel b) (z : ℂ) :
    Commute d.element (asGL m (C.pin b z)) := by
  unfold DualDegreeData.element
  refine Commute.map ?_ (asGL m)
  apply mul_inv_eq_iff_eq_mul.mp
  rw [(C.pinned b hb).2.2.2.2.2.2,d.simple_value b hb,Units.val_one,one_mul]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreePin


section SourceDegreeGaloisPower
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D) (g : Field.absoluteGaloisGroup F)


theorem DualDegreeData.galois_power (b : Weight r) (i : Fin d.d)
    (z : (AlgebraicClosure F)ˣ) :
    (Units.map g.toRingEquiv.toMonoidHom z) ^ pairing (d.a i) (C.chars g b) =
      (Units.map g.toRingEquiv.toMonoidHom z) ^ pairing (d.a i) b := by
  let x := D.source.t (coEval b z)
  have eq : entriesInv (Matrix.GeneralLinearGroup.map g.toRingEquiv.toRingHom x) =
      g.toRingEquiv.toRingHom ∘ entriesInv x := by
    funext j
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  have he : g.toRingEquiv.toRingHom.comp (algebraMap F (AlgebraicClosure F)) =
      algebraMap F (AlgebraicClosure F) := RingHom.ext fun a => g.commutes a
  rw [← map_zpow _ z (pairing (d.a i) b),← eval_pair,← eval_pair,← d.restricts,← d.restricts]
  apply Units.ext
  rw [(d.c i).value]
  change _ = g.toRingEquiv.toRingHom (((d.c i).χ _ ⟨x,D.source.inside ⟨_,rfl⟩⟩) : AlgebraicClosure F)
  rw [(d.c i).value, eval₂_comp_left,he,← eq]
  unfold x
  rw [C.equivariant]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeGaloisPower


section SourceDegreeGaloisWeight
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D) (g : Field.absoluteGaloisGroup F)



theorem DualDegreeData.galois_pair (b : Weight r) (i : Fin d.d) :
    pairing (d.a i) (C.chars g b) = pairing (d.a i) b := by
  apply sub_eq_zero.mp
  apply unit_exponent_zero (K := AlgebraicClosure F)
  intro z
  let w := Units.map g.toRingEquiv.symm.toMonoidHom z
  have he : Units.map g.toRingEquiv.toMonoidHom w = z :=
    Units.ext (g.toRingEquiv.apply_symm_apply z.val)
  have eq := d.galois_power C g b i w
  rw [he] at eq
  rw [zpow_sub,eq,mul_inv_cancel]

theorem DualDegreeData.galois_weight (b : Weight r) :
    wtEval (C.chars g b) (∏ i, coEval (d.a i) (d.z i)) =
    wtEval b (∏ i, coEval (d.a i) (d.z i)) := by
  let w (a : Weight r) : SplitPoints r ℂ →* ℂˣ := {
    toFun := wtEval a
    map_one' := by simp [wtEval]
    map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib] }
  change w (C.chars g b) (∏ i, _) = w b (∏ i, _)
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change wtEval _ _ = wtEval _ _
  rw [eval_pair,eval_pair,pairing_comm (C.chars g b),pairing_comm b,d.galois_pair C g]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeGaloisWeight


section SourceDegreeLift
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D) (g : Field.absoluteGaloisGroup F)




theorem DualDegreeData.lift_commute : Commute d.element (C.lift g).val := by
  let t := ∏ i, coEval (d.a i) (d.z i)
  obtain ⟨s,hs,hw⟩ := C.transport g t
  have e (b : Weight r) : wtEval b s = wtEval b t := by
    obtain ⟨b,rfl⟩ := (C.chars g).surjective b
    exact (hw b).trans (d.galois_weight C g b).symm
  have he : s = t := by
    funext i
    have h := e (Pi.single i 1)
    simpa [wtEval,Pi.single_apply,apply_ite] using h
  rw [he] at hs
  have h : Commute ((asGL m).symm (C.lift g).val) (D.target.t t) :=
    mul_inv_eq_iff_eq_mul.mp hs
  have hh := h.symm.map (asGL m)
  rw [MulEquiv.apply_symm_apply] at hh
  exact hh

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeLift


section SourceDegreeNeutral
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D)





def BasedDual.simpleGenerators (D : BasedDual G B r) : Set (GLPoints m ℂ) :=
  {x | x ∈ D.target.t.range ∨
    ∃ (b : Weight r) (u : ℂ → GLPoints m ℂ) (z : ℂ), SimpleWeight D.target D.borel b ∧
      (RootMap D.target (neutral B) b u ∨ RootMap D.target (neutral B) (-b) u) ∧ u z = x}

theorem DualDegreeData.neutral_commute
    (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (x : (Module.End ℂ (Fin m → ℂ))ˣ) (hx : x ∈ B.J) : Commute d.element x := by
  let t := ∏ i, coEval (d.a i) (d.z i)
  have h : Subgroup.closure D.simpleGenerators ≤ Subgroup.centralizer {D.target.t t} := by
    rw [Subgroup.closure_le]
    intro y hy
    apply Subgroup.mem_centralizer_iff.mpr
    intro z' hz'
    rw [show z' = D.target.t t from hz']
    rcases hy with ⟨z,rfl⟩|⟨b,u,z,hb,hu,rfl⟩
    · exact ((Commute.all t z).map D.target.t).eq
    have he : wtEval b t = 1 := d.simple_value b hb
    apply mul_inv_eq_iff_eq_mul.mp
    rcases hu with hu|hu
    · rw [hu.2.2.2.2.2.2,he,Units.val_one,one_mul]
    · have hn : wtEval (-b) t = 1 := by
        simpa [wtEval,Finset.prod_inv_distrib] using congrArg Inv.inv he
      rw [hu.2.2.2.2.2.2,hn,Units.val_one,one_mul]
  have hy : (asGL m).symm x ∈ neutral B := by
    change asGL m ((asGL m).symm x) ∈ B.J
    rwa [MulEquiv.apply_symm_apply]
  have hc : Commute (D.target.t t) ((asGL m).symm x) :=
    Subgroup.mem_centralizer_iff.mp (h (hgen hy)) _ rfl
  have e := hc.map (asGL m)
  rw [MulEquiv.apply_symm_apply] at e
  exact e

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeNeutral


section SourceDegreeMatch
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open ResearchSupport.Defs.Ramanujan.Integration
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D)






include C in
theorem DualDegreeData.commutes (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (x : B.G) : Commute d.element x.val := by
  obtain ⟨g,hg⟩ := C.decompose x
  have h := (d.neutral_commute hgen _ hg).mul_right (d.lift_commute C g)
  change Commute d.element ((x.val * (C.lift g).val⁻¹) * (C.lift g).val) at h
  rwa [inv_mul_cancel_right] at h

variable {v : Ramanujan.Place F} (p : PlaceLift v) {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
  {P Q : LocalWD p.frame (localDual B p)}

theorem DualDegreeData.match_iff (h : IsDegreeTwist d p P Q) :
    FullMatchAt s p t Q ↔ TwistedMatch s p t (d.element ^ (placeDegree k v : ℤ))
      (fun w => (P.r w).val) P.N := by
  apply twist_match_iff s p t Q _ _ _ 1 B.J.one_mem
  · intro w
    rw [h.2 w]
    simp [DualDegreeData.weilValue,zpow_mul]
  · rw [h.1]
    simp [conjMap]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeMatch


section SourceCentralTangent
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

theorem tangent_linear_zero {N : Module.End ℂ V} (h : Tangent J N)
    (f : Module.Dual ℂ (Module.End ℂ V)) (hf : ∀ g ∈ J, f g.val = 0) : f N = 0 := by
  have he (x : Module.End ℂ V) : test (X f) x = f x := eval_X _
  have hv : Vanishes J (X f) := fun g hg => (he g.val).trans (hf g hg)
  have hd := h _ hv
  simp only [he,map_add,map_smul,smul_eq_mul] at hd
  have ha := (hasDerivAt_const (0 : ℂ) (f 1)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (f N))
  simpa using ha.unique hd

theorem tangent_commute {N : Module.End ℂ V} (h : Tangent J N)
    (z : (Module.End ℂ V)ˣ) (hz : ∀ g ∈ J, Commute z g) : conjMap z N = N := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  refine tangent_linear_zero h (l.comp (conjMap z - LinearMap.id)) ?_
  intro g hg
  have e : conjMap z g.val = g.val :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mpr (hz g hg).eq)
  change l (conjMap z g.val - g.val) = 0
  rw [e,sub_self,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceCentralTangent


section SourceShiftTransport
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [Group W] [TopologicalSpace W] {B : DualFrame W V} {D : WeilFrame W}
    (P Q : LocalWD D B) (z : W → B.G)
    (hz : ∀ w, ∀ g ∈ B.J, Commute (z w).val g)

include hz in
theorem LocalWD.transport_shift (a : B.G) (h : ∀ w, a * P.r w * a⁻¹ = z w * Q.r w) :
    Q.twisted (conjMap a.val P.N) := by
  have ht := Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J a.val
    (B.normal _ a.property) _ P.tangent
  refine ⟨ht,fun w => ?_⟩
  have hu := Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J (Q.r w).val
    (B.normal _ (Q.r w).property) _ ht
  have e : conjMap (z w).val (conjMap (Q.r w).val (conjMap a.val P.N)) =
      conjMap (Q.r w).val (conjMap a.val P.N) := tangent_commute hu (z w).val (hz w)
  rw [← e,Integration.conj_mul,← Subgroup.coe_mul,← h]
  exact rebase_covariance a.val (P.r w).val _ _ (P.covariance w)

include hz in
theorem LocalWD.transport_unshift (a : B.G) (ha : a.val ∈ B.J)
    (h : ∀ w, a * P.r w * a⁻¹ = z w * Q.r w) :
    P.twisted (conjMap a.val⁻¹ Q.N) := by
  apply Q.transport_shift P (fun w => (z w)⁻¹) (fun w g hg => (hz w g hg).inv_left) a⁻¹
  intro w
  have hc : Commute (z w) a := Subtype.ext (hz w _ ha).eq
  have e : Q.r w = (z w)⁻¹ * (a * P.r w * a⁻¹) := by rw [h,inv_mul_cancel_left]
  rw [e,← mul_assoc,hc.inv_left.inv_right.eq.symm]
  group

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceShiftTransport


section SourcePureShiftMatch
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B)

theorem LocalWD.pure_shift_match (Q : LocalWD D B) (z : W → B.G)
    (hz : ∀ w, ∀ g ∈ B.J, Commute (z w).val g)
     (hp : PureZero P) (hq : Q.openOrbit)
    (a : B.G) (ha : a.val ∈ B.J) (h : ∀ w, a * P.r w * a⁻¹ = z w * Q.r w) :
    ∃ g : B.G, g.val ∈ B.J ∧ (∀ w, g * P.r w * g⁻¹ = z w * Q.r w) ∧
      conjMap g.val P.N = Q.N := by
  obtain ⟨q,hq,hv⟩ := hq
  let r := MvPolynomial.rename (fun l => l.comp (conjMap a.val)) q
  have e (x) : atMatrix r x = atMatrix q (conjMap a.val x) := by
    unfold atMatrix r
    rw [MvPolynomial.eval_rename]
    rfl
  have hex : ∃ x ∈ P.monoOrbit, atMatrix r x ≠ 0 := by
    by_contra! hn
    have hz := P.pure_dense hp r hn _ (P.transport_unshift Q z hz a ha h)
    rw [e,Integration.conj_mul,mul_inv_cancel] at hz
    exact hq (by simpa [conj_apply] using hz)
  obtain ⟨_,⟨u,huj,ur,rfl⟩,hn⟩ := hex
  rw [e,Integration.conj_mul] at hn
  have he (w) : a*u * P.r w * (a*u)⁻¹ = z w * Q.r w := by
    rw [mul_inv_rev,mul_assoc a u,mul_assoc,← mul_assoc (u * _),ur,← mul_assoc,h]
  obtain ⟨v,hvj,vr,vn⟩ := hv _ (P.transport_shift Q z hz (a*u) he) hn
  refine ⟨v⁻¹ * (a*u),B.J.mul_mem (B.J.inv_mem hvj) (B.J.mul_mem ha huj),?_,?_⟩
  · intro w
    calc
      _ = v⁻¹ * ((a*u) * P.r w * (a*u)⁻¹) * v := by group
      _ = z w * Q.r w := by
        have hc : Commute (z w) v := Subtype.ext (hz w _ hvj).eq
        rw [he,← mul_assoc,hc.inv_right.eq.symm,mul_assoc,mul_assoc]
        exact congrArg (fun x => z w * x) (by nth_rw 1 [← vr w]; group)
  · change conjMap (v.val⁻¹ * (a*u).val) P.N = Q.N
    rw [← Integration.conj_mul,← vn,conjugate_cancel]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePureShiftMatch


section SourceShiftedWeil
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D) (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
  {v : Ramanujan.Place F} (p : PlaceLift v) {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
  (P Q : LocalWD p.frame (localDual B p))

def DualDegreeData.shift (w : p.weil) : B.G :=
  ⟨d.weilValue p w,B.sub (B.J.zpow_mem d.neutral_mem _)⟩

include hgen in
theorem DualDegreeData.shift_central (w : p.weil) (x) (hx : x ∈ B.J) :
    Commute (d.shift p w).val x :=
  (d.neutral_commute hgen x hx).zpow_left _

def DualDegreeData.shiftedWeil (C : PinnedAction D)
    (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators) (ρ : p.weil →* B.G) : p.weil →* B.G where
  toFun w := d.shift p w * (ρ w)
  map_one' := by
    have e : d.shift p 1 = 1 := Subtype.ext (by simp [shift,weilValue])
    rw [e,map_one,one_mul]
  map_mul' w u := by
    have e : d.shift p (w*u) = d.shift p w * d.shift p u := by
      apply Subtype.ext
      simp [shift,weilValue,mul_add,zpow_add]
    have hc : Commute (d.shift p u) (ρ w) :=
      Subtype.ext ((d.commutes C hgen (ρ w)).zpow_left _).eq
    rw [e,map_mul,mul_assoc,← mul_assoc (d.shift p u),hc.eq,mul_assoc,mul_assoc]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceShiftedWeil


section SourceTwistedOfWeil
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D) (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
  {v : Ramanujan.Place F} (p : PlaceLift v) {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
  (P Q : LocalWD p.frame (localDual B p))

theorem DualDegreeData.twisted_of_weil
    (hw : WDRestriction s p t P) (hp : PureZero P) (hq : Q.openOrbit)
    (a : B.G) (ha : a.val ∈ B.J)
    (h : ∀ w, a * (show B.G from P.r w) * a⁻¹ = d.shiftedWeil p C hgen Q.r w) :
    TwistedMatch s p t (d.element ^ (placeDegree k v : ℤ)) (fun w => (Q.r w).val) Q.N := by
  obtain ⟨g,hg,hr,hn⟩ := P.pure_shift_match Q (d.shift p) (d.shift_central hgen p) hp hq a ha h
  have hm : FullMatchAt s p t P := by
    refine ⟨P,hw,1,B.J.one_mem,by simp,?_⟩
    simp [conjMap]
  refine (twist_match_iff s p t P _ _ _ g⁻¹ (B.J.inv_mem hg) ?_ ?_).mp hm
  · intro w
    have e : g.val * (P.r w).val * g.val⁻¹ =
        d.weilValue p w * (Q.r w).val := congrArg Subtype.val (hr w)
    simp only [DualDegreeData.weilValue,zpow_mul] at e
    rw [← e]
    change g.val⁻¹ * (g.val * (P.r w).val * g.val⁻¹) * (g.val⁻¹)⁻¹ = _
    group
  · rw [← hn]
    exact conjugate_cancel g.val P.N

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTwistedOfWeil


section SourceDegreeWord
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D) (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
  {v : Ramanujan.Place F} (p : PlaceLift v) {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : PadicAlgCl ℓ ≃+* ℂ} (s : GlobalLabel F ℓ ι B) (t : TameSystem p ℓ)
  (P Q : LocalWD p.frame (localDual B p))

def DualDegreeData.degreeWord (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (b : ExcursionWord p.weil B.G B.J) :=
  centralWord (fun w => (d.shift p w).val) (fun w => (d.shift p w).property)
    (d.shift_central hgen p) b

theorem DualDegreeData.degreeWord_value (b : ExcursionWord p.weil B.G B.J) :
    jointValue Q.r (d.degreeWord p hgen b) = jointValue (d.shiftedWeil p C hgen Q.r) b := by
  unfold jointValue degreeWord centralWord
  dsimp only
  rw [read_leftTuple]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeWord


section SourceWeightSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

def weightCharacter (K : Type) [Field K] (a : Weight r) : SplitPoints r K →* K where
  toFun t := (wtEval a t : K)
  map_one' := by simp [wtEval]
  map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib]

def weightSpan (K : Type) [Field K] (r : ℕ) : Submodule K (SplitPoints r K → K) :=
  span K (Set.range (fun a : Weight r => ⇑(weightCharacter K a)))

theorem weightSpan.one : (1 : SplitPoints r K → K) ∈ weightSpan K r := by
  apply subset_span
  refine ⟨0,?_⟩
  funext t
  simp [weightCharacter,wtEval]

theorem weightSpan.mul {f g : SplitPoints r K → K}
    (hf : f ∈ weightSpan K r) (hg : g ∈ weightSpan K r) : f * g ∈ weightSpan K r := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    refine subset_span ⟨a+b,?_⟩
    funext t
    simp [weightCharacter,wtEval,zpow_add,Finset.prod_mul_distrib]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeightSpan


section SourceWeightCharacter
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

theorem weightSpan.character (χ : SplitPoints r K →* K)
    (h : ⇑χ ∈ weightSpan K r) : ∃ a : Weight r, weightCharacter K a = χ := by
  let f : (SplitPoints r K →* K) → (SplitPoints r K → K) := fun u => ⇑u
  let S := Set.range (weightCharacter (r := r) K)
  have hi : LinearIndependent K f := linearIndependent_monoidHom _ _
  have hm : f χ ∈ span K (f '' S) := by
    unfold S
    rw [← Set.range_comp]
    exact h
  exact ((hi.linearIndepOn S).mem_span_iff.mp hm) (hi.linearIndepOn _)

theorem LaurentCoord.span_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    f ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : f = ∑ a ∈ s, c a • ⇑(weightCharacter K a) := by
    funext t
    rw [hc,Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨a,rfl⟩)

theorem LaurentCoord.inv_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    (fun t => f t⁻¹) ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : (fun t => f t⁻¹) = ∑ a ∈ s, c a • ⇑(weightCharacter K (-a)) := by
    funext t
    rw [Finset.sum_apply,hc]
    simp [weightCharacter,wtEval]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨-a,rfl⟩)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeightCharacter


section SourceTorusRegularSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

open MvPolynomial
variable {n : ℕ} {H : Subgroup (GLPoints n K)} (T : TorusChart r H)

theorem TorusChart.entries_span (i : MatrixSlot n) :
    (fun t => entriesInv (T.t t) i) ∈ weightSpan K r := by
  rcases i with ⟨b,j,l⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,map_inv] using (T.regular j l).inv_mem
  · exact (T.regular j l).span_mem

theorem TorusChart.regular_span {F : Type} [Field F] (φ : F →+* K) (p : Reg n F) :
    (fun t => eval₂ φ (entriesInv (T.t t)) p) ∈ weightSpan K r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C]
    have he : (fun _ : SplitPoints r K => φ a) = φ a • (1 : SplitPoints r K → K) := by
      ext; simp
    rw [he]
    exact Submodule.smul_mem _ _ weightSpan.one
  | add p q hp hq =>
    simp only [eval₂_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [eval₂_mul,eval₂_X]
    exact weightSpan.mul hp (T.entries_span i)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTorusRegularSpan
