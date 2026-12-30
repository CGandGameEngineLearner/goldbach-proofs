import Conjectures.GeneralizedRamanujan.UniformCuspSupport

/- EDGE-Public IV C3. Uniform support and compact representatives.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/

section SourceDeep
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel MeasureTheory
noncomputable section
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {a : InnerCocycle H} (P : InnerPresentation a) (Λ : CenterLattice H k)
  (K : Subgroup H.adelic)

def DeepCusp (g : H.adelic) : Prop :=
  ∃ R U : GroupModel F n, R.geom < P.model.geom ∧
    (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) ∧
    IsUnipotentRadicalOf U.geom R.geom ∧
    ∃ h : U.geom ≤ P.model.geom, ∀ x : U.adelic,
      ∃ r : U.points F, g⁻¹ * P.transfer (adelicMap h (x * U.diagonal k r)) * g ∈ K

lemma same_radical {U V R : GroupModel F n}
    (hu : IsUnipotentRadicalOf U.geom R.geom)
    (hv : IsUnipotentRadicalOf V.geom R.geom) : V.geom ≤ U.geom :=
  hu.2.2.2.2 V.geom hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1

lemma adjust_right {A : Type} [Group A] {Γ Z L : Subgroup A} {f : A → ℂ}
    (hf : PeriodicLevel Γ Z L f) {g x y : A}
    (hy : y ∈ Γ) (hr : g⁻¹ * (x * y) * g ∈ L) : f (x⁻¹ * g) = f g := by
  have hz := hf.1 y hy 1 Z.one_mem g _ (L.inv_mem hr)
  rwa [show y * 1 * g * (g⁻¹ * (x * y) * g)⁻¹ = x⁻¹ * g by group] at hz

lemma rational_image {U : GroupModel F n} (h : U.geom ≤ P.model.geom) (r : U.points F) :
    P.transfer (adelicMap h (U.diagonal k r)) ∈ P.rational k := by
  refine ⟨_,?_,rfl⟩
  rw [adelicMap_diagonal]
  exact ⟨_,rfl⟩

lemma image_mul {V U : GroupModel F n} (i : V.geom ≤ U.geom)
    (h : U.geom ≤ P.model.geom) (j : V.geom ≤ P.model.geom) (x : V.adelic) (z : U.adelic) :
    P.transfer (adelicMap h (adelicMap i x * z)) =
      P.transfer (adelicMap j x) * P.transfer (adelicMap h z) := by
  have eq : adelicMap h (adelicMap i x) = adelicMap j x := by
    apply RestrictedProduct.ext
    intro v
    rfl
  exact (congrArg P.transfer ((map_mul (adelicMap h) (adelicMap i x) z).trans
    (congrArg (fun t => t * adelicMap h z) eq))).trans (map_mul P.transfer _ _)

theorem deep_zero {f : H.adelic → ℂ}
    (hf : PeriodicLevel (P.rational k) Λ.subgroup K f)
    (hc : InnerCuspidal k P f) {g : H.adelic} (hg : DeepCusp k P K g) : f g = 0 := by
  obtain ⟨R,U,hR,hB,hU,h,hg⟩ := hg
  obtain ⟨V,j,hV,μ,hμ,hf'⟩ := hc R hR hB
  let : MeasurableSpace (V.cosets k) := borel _
  have : IsProbabilityMeasure μ := hμ.1
  have he (q : V.cosets k) : f ((P.transfer (adelicMap j q.out))⁻¹ * g) = f g := by
    let i : V.geom ≤ U.geom := same_radical hU hV
    obtain ⟨r,hr⟩ := hg (adelicMap i q.out)
    apply adjust_right hf (rational_image k P h r)
    rw [← image_mul P i h j]
    exact hr
  have hz := (hf' g).2
  simpa only [he,integral_const,probReal_univ,one_smul] using hz
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDeep

section SourceEscape
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Filter Topology
noncomputable section

lemma finite_escape {A : Type} (D : A → A → Prop) (S : Set A)
    (h : ∀ x : ℕ → A, (∀ n, x n ∈ S) → ∃ i j, i < j ∧ D (x i) (x j)) :
    ∃ t : Set A, t.Finite ∧ ∀ g ∈ S, ∃ y ∈ t, D y g := by
  classical
  by_contra! he
  have next (t : Finset A) : ∃ g ∈ S, ∀ y ∈ t, ¬D y g := by
    exact he t t.finite_toSet
  choose f hf hn using next
  let t : ℕ → Finset A := Nat.rec ∅ fun _ s => insert (f s) s
  have hm : Monotone t := monotone_nat_of_le_succ (fun n => Finset.subset_insert _ _)
  obtain ⟨i,j,hij,hd⟩ := h (fun n => f (t n)) (fun n => hf (t n))
  exact hn (t j) _ (hm hij (show f (t i) ∈ t (i+1) from Finset.mem_insert_self _ _)) hd

variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {a : InnerCocycle H} (P : InnerPresentation a) (Λ : CenterLattice H k)
  (K : BundleLevel H.adelic)

def repeats (y g : H.adelic) : Prop :=
  ∃ x ∈ P.rational k, ∃ z ∈ Λ.subgroup, ∃ u ∈ K.group, g = x * z * y * u

def SiegelEscape : Prop :=
  ∀ g : ℕ → H.adelic, (∀ i j, i < j → ¬ repeats k P Λ K (g i) (g j)) →
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (γ : ℕ → P.rational k)
        (R U : GroupModel F n) (h : U.geom ≤ P.model.geom),
      R.geom < P.model.geom ∧ (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) ∧
      IsUnipotentRadicalOf U.geom R.geom ∧
      ∀ C : Set U.adelic, IsCompact C → ∀ W ∈ 𝓝 (1 : H.adelic),
        ∀ᶠ m in atTop, ∀ x ∈ C,
          let y := (γ m).val * g (s m)
          y⁻¹ * P.transfer (adelicMap h x) * y ∈ W

def RadicalCompact : Prop :=
  ∀ R U : GroupModel F n, U.geom ≤ P.model.geom → R.geom < P.model.geom →
    (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) →
    IsUnipotentRadicalOf U.geom R.geom →
    ∃ C : Set U.adelic, IsCompact C ∧ ∀ x : U.adelic, ∃ r : U.points F, x * U.diagonal k r ∈ C

theorem escaping_zero (hs : SiegelEscape k P Λ K) (hu : RadicalCompact k P)
    (g : ℕ → H.adelic) (h : ∀ i j, i < j → ¬ repeats k P Λ K (g i) (g j)) :
    ∃ i, ∀ f : H.adelic → ℂ, PeriodicLevel (P.rational k) Λ.subgroup K.group f →
      InnerCuspidal k P f → f (g i) = 0 := by
  obtain ⟨s,_,γ,R,U,j,hR,hB,hU,hl⟩ := hs g h
  obtain ⟨C,hC,hr⟩ := hu R U j hR hB hU
  obtain ⟨m,hm⟩ := (hl C hC K.group (K.op.mem_nhds K.group.one_mem)).exists
  have hd : DeepCusp k P K.group ((γ m).val * g (s m)) := by
    refine ⟨R,U,hR,hB,hU,j,fun x => ?_⟩
    obtain ⟨r,hr⟩ := hr x
    exact ⟨r,hm _ hr⟩
  refine ⟨s m,fun f hf hc => ?_⟩
  have he := hf.1 _ (γ m).property _ Λ.subgroup.one_mem (g (s m)) _ K.group.one_mem
  rw [mul_one,mul_one] at he
  exact he.symm.trans (deep_zero k P Λ K.group hf hc hd)

theorem support_reduction (hs : SiegelEscape k P Λ K) (hu : RadicalCompact k P) :
    ∃ C : Set H.adelic, IsCompact C ∧ ∀ f : H.adelic → ℂ,
      PeriodicLevel (P.rational k) Λ.subgroup K.group f →
      InnerCuspidal k P f → ∀ g, f g ≠ 0 →
      ∃ x ∈ P.rational k, ∃ z ∈ Λ.subgroup, ∃ c ∈ C, ∃ u ∈ K.group, g = x * z * c * u := by
  let S := {g | ∃ f : H.adelic → ℂ, PeriodicLevel (P.rational k) Λ.subgroup K.group f ∧
    InnerCuspidal k P f ∧ f g ≠ 0}
  have h (g : ℕ → H.adelic) (hg : ∀ m, g m ∈ S) :
      ∃ i j, i < j ∧ repeats k P Λ K (g i) (g j) := by
    by_contra! hn
    obtain ⟨m,hm⟩ := escaping_zero k P Λ K hs hu g hn
    obtain ⟨f,hf,hc,he⟩ := hg m
    exact he (hm f hf hc)
  obtain ⟨C,hC,hf⟩ := finite_escape _ S h
  refine ⟨C,hC.isCompact,fun f h₁ h₂ g h₃ => ?_⟩
  obtain ⟨y,hy,x,hx,z,hz,u,hu,he⟩ := hf g ⟨f,h₁,h₂,h₃⟩
  exact ⟨x,hx,z,hz,y,hy,u,hu,he⟩
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceEscape

section SourceBundle71
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]

def GeometricReduction (K : BundleLevel G.group.adelic) {a : InnerCocycle G.group}
    (P : InnerPresentation a) :=
  SiegelEscape k P Λ K ∧ RadicalCompact k P

theorem finite_from_reduction
    (h : ∀ K, GeometricReduction (G := G) k Λ K (InnerPresentation.identity G.group) ∧
      ∀ i (e : i ≠ I.neutral), GeometricReduction (G := G) k Λ K (J i e)) :
    BundleFinite (G := G) k I J Λ := by
  apply (Conjectures.GeneralizedRamanujan.UniformCuspSupport F n G k I J Λ).mpr
  intro K
  obtain ⟨⟨hs,hr⟩,hi⟩ := h K
  refine ⟨support_reduction k _ Λ K hs hr,fun i e => ?_⟩
  exact support_reduction k _ Λ K (hi i e).1 (hi i e).2
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceBundle71
