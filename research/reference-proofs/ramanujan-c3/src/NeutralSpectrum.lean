import ReductiveSpectrum





-- source PairSplitting
section SourceStronger

open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
namespace GRMirror
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {K : Subgroup (End ℂ V)ˣ} {ρ : K →* End ℂ W}

theorem stronger (hc : UnitClosed K)
    (red : ∀ H, normalPart H K → unipotentPart H → H = ⊥)
    (hr : RegularGraph K ρ) : Set.Finite (Set.range ρ) ∨ StrongTrace ρ := by
  obtain ⟨d,hd,hj,ht⟩ := regular_trace hc red ρ hr
  let S := (Submodule.span ℂ (directions K)).map d
  have e (Y : End ℂ W) : Y ∈ S ↔ ∃ X, joint K ρ X Y := by
    simp only [S,Submodule.mem_map,joint_iff hc hd]
  by_cases hs : S = ⊥
  · left
    apply finite_image Conjectures.GeneralizedRamanujan.CriticalFiniteValues hc hr
    intro X u hu l v
    have hm : d X ∈ S := (e _).mpr ⟨X,(hj _ _).mpr
      ⟨⟨_,hu,fun z => (u z).property⟩,rfl⟩⟩
    rw [hs,Submodule.mem_bot] at hm
    simpa [hm] using hd X u hu l v
  right
  refine ⟨S,hs,?_,?_,?_⟩
  · intro g Y hy
    obtain ⟨X,h⟩ := (e _).mp hy
    exact (e _).mpr ⟨_,joint_conj ρ g h⟩
  · intro Y hy h
    obtain ⟨X,hx⟩ := (e _).mp hy
    obtain ⟨hzx,rfl⟩ := (hj _ _).mp hx
    exact ht X hzx fun Z hz => h _ ((e _).mpr ⟨Z,(hj _ _).mpr ⟨hz,rfl⟩⟩)
  intro Y hy
  obtain ⟨X,u,_,hf⟩ := (e _).mp hy
  by_contra h
  obtain ⟨l,hl,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have he : (fun z => l (ρ (u z))) = fun _ => l 1 := by
    funext z
    have hm := Submodule.mem_map_of_mem (f := l)
      (Submodule.subset_span (R := ℂ) (s := Set.range (fun g => ρ g - 1))
        (show ρ (u z) - 1 ∈ _ from ⟨u z,rfl⟩))
    rw [hp,Submodule.mem_bot,map_sub,sub_eq_zero] at hm
    exact hm
  have h1 := scalar_derivative hf l
  change HasDerivAt (fun z => l (ρ (u z))) (l Y) 0 at h1
  rw [he] at h1
  exact hl (h1.unique (hasDerivAt_const (0 : ℂ) (l 1)))

variable {G J : Subgroup (End ℂ V)ˣ} {σ : inside G J →* End ℂ W}
def into (h : J ≤ G) : J →* inside G J where
  toFun g := ⟨⟨g.val,h g.property⟩,g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma regular_inside (h : J ≤ G) (hr : RationalSingle σ) :
    RegularGraph J (σ.comp (into h)) := by
  intro l v
  obtain ⟨p,hp⟩ := hr v l
  obtain ⟨q,hq⟩ := p.property
  refine ⟨q,fun g => ?_⟩
  rw [MonoidHom.comp_apply,← hp (into h g)]
  exact congrFun hq.symm (fun _ => (into h g).val)

variable {τ : (Fin 2 → inside G J) →* End ℂ W}
theorem pair_step (h : J ≤ G) (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (hr : RationalPair τ) (j : Fin 2) :
    Set.Finite (Set.range (τ.comp (factorIn _ j))) ∨ TraceSpace τ := by
  rcases stronger hc red (regular_inside h (rational_factor hr j)) with f | t
  · left
    apply f.subset
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨a.val.val,a.property⟩,rfl⟩
  · right
    refine strong_transfer ((factorIn _ j).comp (into h)) t ?_
    intro g
    obtain ⟨a,ha⟩ := factor_conj j g
    exact ⟨⟨a.val.val,a.property⟩,fun x => ha (into h x)⟩

theorem pair_cases (h : J ≤ G) (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (hr : RationalPair τ) :
    Set.Finite (Set.range τ) ∨ TraceSpace τ := by
  rcases pair_step h hc red hr 0 with f | t
  · rcases pair_step h hc red hr 1 with g | t
    · left
      apply (Set.Finite.image2 (· * ·) f g).subset
      rintro _ ⟨a,rfl⟩
      have e : a = factorIn _ 0 (a 0) * factorIn _ 1 (a 1) := by
        funext i
        change a i = (if i = 0 then a 0 else 1) * (if i = 1 then a 1 else 1)
        fin_cases i
        · exact (mul_one _).symm
        · exact (one_mul _).symm
      exact ⟨_,⟨a 0,rfl⟩,_,⟨a 1,rfl⟩,(map_mul τ _ _).symm.trans (congrArg τ e.symm)⟩
    · exact Or.inr t
  · exact Or.inr t

lemma pair_compl (h : J ≤ G) (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥)
    (hr : RationalPair τ) (U : Submodule ℂ W) (hs : RepStable τ U) :
    ∃ P : Submodule ℂ W, IsCompl U P ∧ RepStable τ P := by
  apply complement_of_reduction hs
  intro N hn M hm
  rcases pair_cases h hc red (rational_on (rational_conj hr) hn) with f | t
  · exact finite_cut f M hm
  · exact Or.inr (cut_of_space t hm)

set_option synthInstance.maxHeartbeats 60000 in
theorem split (h : J ≤ G) (hc : UnitClosed J)
    (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥) (n : ℕ) :
    SplitFiniteTranslations G J n := by
  intro P hw hs U hu hU
  let U' := U.comap P.subtype
  have hstable : ∀ a (x : P), x ∈ U' → shiftPair hs a x ∈ U' :=
    fun a _ hx => hU _ _ (J.inv_mem (a 0).property) (a 1).property _ hx
  obtain ⟨Q,hq,hsQ⟩ := pair_compl h hc red (W := ↥P) (rational_shift hs) U' hstable
  exact ⟨Q.map P.subtype,lift_stable hs Q hsQ,lift_complement P U hu Q hq⟩

open ResearchSupport.Defs.Ramanujan.Integration
omit [FiniteDimensional ℂ V] in
theorem closed_inside (h : RelativelyClosed J) : UnitClosed J := by
  intro x hx
  apply h
  intro q hq
  have he := hx (moveTest 1 q) (fun y hy => by
    rw [moveTest_eval,mul_one]
    exact hq y hy)
  rwa [moveTest_eval,mul_one] at he

theorem split_inside {Γ : Type} [Group Γ] [TopologicalSpace Γ] (B : DualFrame Γ V)
    (red : ∀ H, normalPart H B.J → unipotentPart H → H = ⊥) (n : ℕ) :
    SplitFiniteTranslations B.G B.J n :=
  split B.sub (closed_inside B.closed) red n


end GRMirror
end
end SourceStronger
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
    (red : ∀ H, normalPart H B.J → unipotentPart H → H = ⊥)
    (hP : ParabolicLaw B.G B.J)
    (hf : BundleFinite k I J Λ)
    (r : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)

include red hP hf r ha hi hπ hne hℓ in
theorem neutral_spectrum :
    {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz (fun K => wordOperator (L K)) E} =
    GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s} :=
  full_spectrum k I J Λ hr hc hu hz _ (GRMirror.split_inside B red) (reduce_groups (frame_closed B) (GRMirror.complete _) hP) hf r
    (fun K => component_leg B _ (r K) (ha K))
    (fun K => inertia_leg B _ (hi K)) hπ hne hℓ

include red hP hf r ha hi hπ hne hℓ in
theorem neutral_spectrum_nonempty (hg : GloballyGeneric G k π e)
    (K : BundleLevel G.group.adelic) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s := by
  obtain ⟨E,hE⟩ := generic_occurring k I J Λ hr hc hu hz (fun K => wordOperator (L K)) hf r hπ hg K
  obtain ⟨s,hs,_⟩ := Set.ext_iff.mp (leg_spectrum k I J Λ hr hc hu hz L (GRMirror.split_inside B red) (GRMirror.complete _) hP hf r ha hi hπ hne hℓ) E |>.mp hE
  exact ⟨s,hs⟩

end
end ResearchSupport.Defs.Ramanujan.C3
