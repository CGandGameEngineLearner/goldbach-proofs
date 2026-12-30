import IntegralWeights
import Conjectures.GeneralizedRamanujan.OptimalIntegralGrading

section SourceFiniteComponent
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3 MvPolynomial
noncomputable section
namespace GRHull
variable {m : ℕ} {K H : Subgroup (GLPoints m ℂ)}
    {D : Type} [Group D] [Finite D]

lemma identity_patch (hc : ZClosed H) (f : K →* D) (e : ∀ x : K, f x = 1 ↔ x.val ∈ H) :
    ∃ p : Reg m ℂ, eval (entriesInv (1 : GLPoints m ℂ)) p ≠ 0 ∧
      ∀ x : K, eval (entriesInv x.val) p ≠ 0 → f x = 1 := by
  classical
  let I := {d : f.range // d.val ≠ 1}
  let _ := Fintype.ofFinite I
  choose r hr using fun i : I => i.val.property
  have sep (i : I) : ∃ q : Reg m ℂ, (∀ y ∈ H, eval (entriesInv y) q = 0) ∧
      eval (entriesInv ((r i).val⁻¹)) q ≠ 0 := by
    by_contra! h
    have z := (e (r i)⁻¹).mpr (hc _ h)
    rw [map_inv,inv_eq_one,hr] at z
    exact i.property z
  choose q hq hn using sep
  let poly := fun i => bind₁ (leftSlots (r i).val⁻¹) (q i)
  refine ⟨∏ i, poly i,?_,?_⟩
  · rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold poly
    rw [eval_leftShift,mul_one]
    exact hn i
  · intro x hx
    by_contra he
    let i : I := ⟨⟨f x,x,rfl⟩,he⟩
    have h : f (r i) = f x := hr i
    have hm := (e ((r i)⁻¹ * x)).mp (by rw [map_mul,map_inv,h,inv_mul_cancel])
    rw [map_prod] at hx
    apply (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
    unfold poly
    rw [eval_leftShift]
    exact hq i _ hm

lemma irreducible_finite (hc : ZClosed H) (hi : ZIrreducible K)
    (f : K →* D) (e : ∀ x : K, f x = 1 ↔ x.val ∈ H) : K ≤ H := by
  obtain ⟨p,hp,h⟩ := identity_patch hc f e
  intro x hx
  obtain ⟨z,hz,h₁,h₂⟩ := hi p (bind₁ (leftSlots x⁻¹) p) ⟨1,K.one_mem,hp⟩
    ⟨x,hx,by rwa [eval_leftShift,inv_mul_cancel]⟩
  rw [eval_leftShift] at h₂
  let a : K := ⟨x,hx⟩
  let b : K := ⟨z,hz⟩
  have hz' := h (a⁻¹ * b) h₂
  rw [map_mul,map_inv,h b h₁,mul_one,inv_eq_one] at hz'
  exact (e a).mp hz'

variable {F : Type} [Field F] {B : MatrixFrame F m}
theorem unipotent_neutral (hc : ZClosed (neutral B))
    {U : Subgroup (End ℂ (Fin m → ℂ))ˣ} (h : U ≤ B.G) (hu : unipotentPart U) :
    U ≤ B.J := by
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let P := U.comap (asGL m).toMonoidHom
  let i : P →* B.G := {
    toFun := fun x => ⟨asGL m x.val,h x.property⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
  have hi : ZIrreducible P := by
    apply Conjectures.GeneralizedRamanujan.UnipotentIrreducible
    intro x hx
    let e := Matrix.toLinAlgEquiv' (n := Fin m) (R := ℂ)
    have hy : IsNilpotent (e (x.val - 1)) := by
      rw [map_sub,map_one]
      exact hu _ hx
    simpa using hy.map e.symm
  have hs := irreducible_finite hc hi (B.proj.comp i) (fun x => B.kernel (i x))
  intro u hu'
  have hm : (asGL m).symm u ∈ P := by
    change (asGL m) ((asGL m).symm u) ∈ U
    rwa [MulEquiv.apply_symm_apply]
  have he : (asGL m) ((asGL m).symm u) ∈ B.J := hs hm
  rwa [MulEquiv.apply_symm_apply] at he


end GRHull
end
end SourceFiniteComponent

section SourceTwoFlags
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {G J : Subgroup (End ℂ V)ˣ}

def TwoFlags (J : Subgroup (End ℂ V)ˣ) (m : ℕ) :=
  ∀ (b a : Frame m V) (w v : Weights m), tor b w ∈ J → tor a v ∈ J →
    ∃ (c : Frame m V) (p q : Equiv.Perm (Fin m)),
      tor c (w ∘ p) ∈ J ∧ tor c (v ∘ q) ∈ J ∧
      adapted b w c (w ∘ p) 1 ∧ adapted a v c (v ∘ q) 1

def translateFrame (b : Frame m V) (a : (End ℂ V)ˣ) :=
  b.map (LinearMap.GeneralLinearGroup.toLinearEquiv a)

lemma moved (b : Frame m V) (w : Weights m) (a : (End ℂ V)ˣ) :
    adapted b w (translateFrame b a) w a := by
  have he (i) : translateFrame b a i = a.val (b i) := Basis.map_apply _ _ _
  constructor
  · intro i j h
    by_cases hij : i = j
    · simp [hij]
    rw [← he] at h
    simp [Basis.coord_apply,hij] at h
  · intro i j h
    by_cases hij : i = j
    · simp [hij]
    rw [he,← mul_apply_eq_comp,Units.inv_mul,one_apply_eq_self] at h
    simp [Basis.coord_apply,hij] at h

lemma moved_tor (b : Frame m V) (w : Weights m) (a : (End ℂ V)ˣ) :
    tor (translateFrame b a) w = a * tor b w * a⁻¹ := by
  apply scale_iff.mp
  intro i
  have he : translateFrame b a i = a.val (b i) := Basis.map_apply _ _ _
  rw [he,Units.val_mul,Units.val_mul,mul_apply_eq_comp,← mul_apply_eq_comp (a⁻¹).val,
    Units.inv_mul,one_apply_eq_self,mul_apply_eq_comp,tor_scale b w,map_smul]

lemma common_of_flags (h : TwoFlags J m) (hn : normalPart J G) : Common G J m := by
  rintro b w ⟨g,hg⟩ a
  have ht : tor b w ∈ J := (scale_iff.mp hg).symm ▸ g.property
  have hm : tor (translateFrame b a.val) w ∈ J := by
    rw [moved_tor]
    exact hn.2 _ a.property _ ht
  obtain ⟨c,p,q,hp,hq,h₁,h₂⟩ := h b _ w w ht hm
  refine ⟨c,p,q,⟨_,hp⟩,⟨_,hq⟩,tor_scale _ _,tor_scale _ _,h₁,?_,?_⟩
  · simpa using h₂.1.mul (moved b w a.val).1
  · simpa using (moved b w a.val).2.mul h₂.2

variable {F : Type} [Field F] {B : MatrixFrame F m}
theorem parabolic_of_neutral (h : GeomReductive (neutral B)) (law : OptimalLaw)
    (ha : TwoFlags B.J m) (hi : initial B.J B.J m) : ParabolicLaw B.G B.J := by
  refine reduce_parabolic law (GRMirror.closed_inside B.closed) B.sub
    (common_of_flags ha ⟨B.sub,B.normal⟩) ?_
  exact fun U hu hn hp => hi U (unipotent_neutral h.1 hu hp) hn hp


end GRHull
end
end SourceTwoFlags

open ResearchSupport.Defs.Ramanujan.C3 GRPoint
namespace GRHull
theorem geometric_parabolic {m : ℕ} {F : Type} [Field F] {B : MatrixFrame F m}
    (h : GeomReductive (neutral B)) (ha : TwoFlags B.J m) (hi : initial B.J B.J m) :
    ParabolicLaw B.G B.J :=
  parabolic_of_neutral h Conjectures.GeneralizedRamanujan.OptimalIntegralGrading ha hi
end GRHull
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)

open GRPoint GRTrace WordComparison
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J n)
    (red : GeomReductive (neutral B))
    (flags : GRHull.TwoFlags B.J m) (pos : GRHull.initial B.J B.J m)
    (hf : BundleFinite k I J Λ)
    (r : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)

include red flags pos hf r ha hi hπ hne hℓ in
theorem flags_spectrum :
    {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz (fun K => wordOperator (L K)) E} =
    GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s} :=
  full_spectrum k I J Λ hr hc hu hz _ (GRHull.neutral_split red) (reduce_groups (frame_closed B) (GRMirror.complete _) (GRHull.geometric_parabolic red flags pos)) hf r
    (fun K => component_leg B _ (r K) (ha K))
    (fun K => inertia_leg B _ (hi K)) hπ hne hℓ

include red flags pos hf r ha hi hπ hne hℓ in
theorem flags_spectrum_nonempty (hg : GloballyGeneric G k π e)
    (K : BundleLevel G.group.adelic) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s := by
  obtain ⟨E,hE⟩ := generic_occurring k I J Λ hr hc hu hz (fun K => wordOperator (L K)) hf r hπ hg K
  obtain ⟨s,hs,_⟩ := Set.ext_iff.mp (leg_spectrum k I J Λ hr hc hu hz L (GRHull.neutral_split red) (GRMirror.complete _) (GRHull.geometric_parabolic red flags pos) hf r ha hi hπ hne hℓ) E |>.mp hE
  exact ⟨s,hs⟩

end
end ResearchSupport.Defs.Ramanujan.C3
