import BaseLevel
import Conjectures.GeneralizedRamanujan.GenericBundlePeriod
import Conjectures.GeneralizedRamanujan.AdelicPolynomialCurve

/- EDGE-Public IV C3. Additive layers and pointwise contraction.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/

section SourceLayer
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel MvPolynomial Filter
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (U H N : GroupModel F n)

structure AdditiveLayer where
  sub : N.geom ≤ H.geom
  p : Reg n F
  c : MatrixSlot n → Polynomial F
  add : ∀ (K : Type) [Field K] [Algebra F K] (x y : MatGroup n K),
    x ∈ H.points K → y ∈ H.points K →
    eval₂ (algebraMap F K) (entriesInv (x*y)) p =
      eval₂ (algebraMap F K) (entriesInv x) p + eval₂ (algebraMap F K) (entriesInv y) p
  ker : ∀ (K : Type) [Field K] [Algebra F K] (x : MatGroup n K),
    x ∈ H.points K → (eval₂ (algebraMap F K) (entriesInv x) p = 0 ↔ x ∈ N.points K)
  lift : ∀ (K : Type) [Field K] [Algebra F K] (t : K), ∃ x ∈ H.points K,
    (∀ i, entriesInv x i = (c i).eval₂ (algebraMap F K) t) ∧
    eval₂ (algebraMap F K) (entriesInv x) p = t

inductive SplitModel : GroupModel F n → Prop
  | base (A : GroupModel F n) (h : ∀ (K : Type) [Field K] [Algebra F K], A.points K = ⊥) :
      SplitModel A
  | ext (A B : GroupModel F n) (L : AdditiveLayer A B) (prev : SplitModel B) :
      SplitModel A

def inside : Subgroup U.adelic where
  carrier := {x | ∀ v, (x v).val ∈ H.localPoints v}
  one_mem' v := (H.localPoints v).one_mem
  mul_mem' hx hy v := (H.localPoints v).mul_mem (hx v) (hy v)
  inv_mem' hx v := (H.localPoints v).inv_mem (hx v)

def slot (x : U.adelic) (i : MatrixSlot n) : Adeles F :=
  ⟨fun v => entriesInv (x v).val i,by
    filter_upwards [x.property] with v hv
    rcases i with ⟨b,i,j⟩
    cases b
    · exact hv.2 i j
    · exact hv.1 i j⟩

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

def readPoint (p : Reg n F) (x : U.adelic) := eval₂ (globalDiagonal k) (slot U x) p

theorem readPoint_at (p : Reg n F) (x : U.adelic) (v : Ramanujan.Place F) :
    readPoint U k p x v = eval₂ (embedLocal v) (entriesInv (x v).val) p := by
  unfold readPoint
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C,eval₂_C];rfl
  | add p q hp hq =>
    rw [eval₂_add,eval₂_add,← hp,← hq]
    rfl
  | mul_X p i hp =>
    rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X,← hp]
    rfl


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLayer

section SourceQuotient73
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel MvPolynomial Filter
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (U : GroupModel F n) {H N : GroupModel F n}

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (D : AdditiveLayer H N)

def quotientHom : inside U H →* Multiplicative (Adeles F) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (readPoint U k D.p x.val)) (by
    intro x y
    apply congrArg Multiplicative.ofAdd
    apply RestrictedProduct.ext
    intro v
    change readPoint U k D.p _ v = readPoint U k D.p _ v + readPoint U k D.p _ v
    rw [readPoint_at,readPoint_at,readPoint_at]
    let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    exact D.add (LocalField v) _ _ (x.property v) (y.property v))

theorem quotient_kernel : (quotientHom U k D).ker.map (inside U H).subtype = inside U N := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩ v
    change readPoint U k D.p x.val = 0 at hx
    have he := congrArg (fun t : Adeles F => t v) hx
    change readPoint U k D.p x.val v = 0 at he
    rw [readPoint_at] at he
    let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    exact (D.ker _ _ (x.property v)).mp he
  · intro h
    have hx : g ∈ inside U H := fun v => localInclusion D.sub v (h v)
    refine ⟨⟨g,hx⟩,?_,rfl⟩
    change readPoint U k D.p g = 0
    apply RestrictedProduct.ext
    intro v
    rw [readPoint_at]
    let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    exact (D.ker (LocalField v) _ (hx v)).mpr (h v)

lemma diagonal_read (p : Reg n F) (g : U.points F) :
    readPoint U k p (U.diagonal k g) =
      globalDiagonal k (eval₂ (algebraMap F F) (entriesInv g.val) p) := by
  unfold readPoint
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C,eval₂_C];rfl
  | add p q hp hq => rw [eval₂_add,eval₂_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [eval₂_mul,eval₂_mul,hp,eval₂_X,eval₂_X,map_mul]
    congr 1
    apply RestrictedProduct.ext
    intro v
    rcases i with ⟨b,i,j⟩
    cases b
    · change ((U.atLocal v g).val⁻¹).val i j = embedLocal v ((g.val⁻¹).val i j)
      change ((U.atLocal v g)⁻¹).val.val i j = _
      rw [← map_inv]
      rfl
    · rfl

theorem quotient_rat (h : H.geom ≤ U.geom) (r : F) :
    ∃ y : inside U H, y.val ∈ (U.diagonal k).range ∧
      quotientHom U k D y = Multiplicative.ofAdd (globalDiagonal k r) := by
  obtain ⟨x,hx,_,he⟩ := D.lift F r
  let z : U.points F := ⟨x,geometricInclusion H U h hx⟩
  have hz : U.diagonal k z ∈ inside U H := fun v => (H.atLocal v ⟨x,hx⟩).property
  refine ⟨⟨_,hz⟩,⟨z,rfl⟩,?_⟩
  exact congrArg Multiplicative.ofAdd ((diagonal_read U k D.p z).trans (congrArg (globalDiagonal k) he))


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceQuotient73

section SourceLift73
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel MvPolynomial Filter
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (U : GroupModel F n) {H N : GroupModel F n}

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (D : AdditiveLayer H N)


def CurveLaw : Prop := ∀ (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (H : GroupModel F n)
    (P : MatrixSlot n → Polynomial F),
    (∀ (K : Type) [Field K] [Algebra F K] (t : K), ∃ g ∈ H.points K,
      ∀ i, entriesInv g i = (P i).eval₂ (algebraMap F K) t) →
    ∃ s : ResearchSupport.Defs.Ramanujan.Adeles F → H.adelic,
      Continuous s ∧ ∀ x v i, entriesInv (s x v).val i =
        (P i).eval₂ (ResearchSupport.Defs.Ramanujan.embedLocal v) (x v)

lemma matrix_unique {K : Type} [Field K] {x y : MatGroup n K}
    (h : ∀ i, entriesInv x i = entriesInv y i) : x = y :=
  Units.ext (Matrix.ext fun i j => h (true,i,j))

theorem curve_sec (law : CurveLaw) (h : H.geom ≤ U.geom) :
    ∃ s : Adeles F → U.adelic, Continuous s ∧ ∀ t,
      ∃ ht : s t ∈ inside U H, quotientHom U k D ⟨s t,ht⟩ = Multiplicative.ofAdd t := by
  obtain ⟨s,hc,hs⟩ := law k F n U D.c (by
    intro K _ _ t
    obtain ⟨x,hx,he,_⟩ := D.lift K t
    exact ⟨x,geometricInclusion H U h hx,he⟩)
  refine ⟨s,hc,fun t => ?_⟩
  have hlocal (v : Ramanujan.Place F) :
      (s t v).val ∈ H.localPoints v ∧ readPoint U k D.p (s t) v = t v := by
    let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    obtain ⟨x,hx,he,hp⟩ := D.lift (LocalField v) (t v)
    have eq : (s t v).val = x := matrix_unique fun i => (hs t v i).trans (he i).symm
    rw [readPoint_at,eq]
    exact ⟨hx,hp⟩
  refine ⟨fun v => (hlocal v).1,?_⟩
  exact congrArg Multiplicative.ofAdd (RestrictedProduct.ext _ _ fun v => (hlocal v).2)

theorem from_split (law : CurveLaw) (h : H.geom ≤ U.geom) (hs : SplitModel H) :
    AdditiveSteps (F := F) k (U.diagonal k).range (inside U H) := by
  induction hs with
  | base A ha =>
    have he : inside U A = ⊥ := by
      apply eq_bot_iff.mpr
      intro g hg
      apply Subgroup.mem_bot.mpr
      apply RestrictedProduct.ext
      intro v
      apply Subtype.ext
      let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
      have hv : (g v).val ∈ A.points (LocalField v) := hg v
      rw [ha] at hv
      exact Subgroup.mem_bot.mp hv
    rw [he]
    exact AdditiveSteps.trivial
  | ext A B L _ ih =>
    obtain ⟨s,hc,hs⟩ := curve_sec U k L law h
    exact AdditiveSteps.extend _ _ (quotientHom U k L) s (quotient_kernel U k L)
      hc hs (quotient_rat U k L h) (ih (L.sub.trans h))

theorem split_steps (law : CurveLaw) (hs : SplitModel U) :
    AdditiveSteps (F := F) k (U.diagonal k).range ⊤ := by
  have he : inside U U = ⊤ :=
    top_unique (fun g _ v => (g v).property)
  rw [← he]
  exact from_split U k law le_rfl hs


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLift73

section SourceBaire73
namespace ResearchSupport.Defs.Ramanujan.C3
open Filter Topology GroupModel
noncomputable section

theorem level_uniform {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [T2Space A] [IsTopologicalGroup B] (L : BundleLevel A)
    (K : BundleLevel B) (f : ℕ → A →* B) (hf : ∀ n, Continuous (f n))
    (h : ∀ x, ∀ᶠ n in atTop, f n x ∈ K.group) (C : Set A) (hc : IsCompact C) :
    ∀ᶠ n in atTop, ∀ x ∈ C, f n x ∈ K.group := by
  let S (n : ℕ) : Subgroup A := {
    carrier := {x | ∀ m ≥ n, f m x ∈ K.group}
    one_mem' := fun m _ => by rw [map_one];exact K.group.one_mem
    mul_mem' := fun hx hy m hm => by rw [map_mul];exact K.group.mul_mem (hx m hm) (hy m hm)
    inv_mem' := fun hx m hm => by rw [map_inv];exact K.group.inv_mem (hx m hm) }
  have hs : Monotone S := fun _ _ h _ hx m hm => hx m (h.trans hm)
  have cl (n) : IsClosed (S n : Set A) := by
    have he : (S n : Set A) = ⋂ m ≥ n, (f m) ⁻¹' (K.group : Set B) := by
      ext x
      simp only [Set.mem_iInter,Set.mem_preimage]
      rfl
    rw [he]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      (K.group.isClosed_of_isOpen K.op).preimage (hf m)
  have : CompactSpace L.group := isCompact_iff_compactSpace.mp L.compact
  have cov : ⋃ n, (Subtype.val : L.group → A) ⁻¹' (S n : Set A) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h x.val)
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (cl n).preimage continuous_subtype_val) cov
  have hn : (S n : Set A) ∈ 𝓝 x.val :=
    (L.op.isOpenEmbedding_subtypeVal.map_nhds_eq x) ▸
      (show (S n : Set A) ∈ Filter.map Subtype.val (𝓝 x) from mem_interior_iff_mem_nhds.mp hx)
  let T := fun i : ℕ => (S (n+i) : Set A)
  have op (i) : IsOpen (T i) :=
    (S (n+i)).isOpen_of_mem_nhds (mem_of_superset hn (hs (Nat.le_add_right _ _)))
  have mono : Monotone T := fun _ _ hij => hs (Nat.add_le_add_left hij n)
  have sub : C ⊆ ⋃ i, T i := by
    intro y _
    obtain ⟨m,hm⟩ := eventually_atTop.1 (h y)
    exact Set.mem_iUnion.mpr ⟨m,hs (Nat.le_add_left m n) hm⟩
  obtain ⟨i,hi⟩ := hc.elim_directed_cover T op sub mono.directed_le
  exact eventually_atTop.2 ⟨n+i,fun m hm y hy => hi hy m hm⟩


end
end ResearchSupport.Defs.Ramanujan.C3
end SourceBaire73

section SourcePoint73
namespace ResearchSupport.Defs.Ramanujan.C3
open Filter Topology GroupModel
noncomputable section
variable {F : Type} [Field F] {n : ℕ} {H : GroupModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {a : InnerCocycle H} (P : InnerPresentation a) (Λ : CenterLattice H k)
  (K : BundleLevel H.adelic)

theorem split_compact (U : GroupModel F n) (hu : SplitModel U) :
    ∃ C : Set U.adelic, IsCompact C ∧ ∀ x : U.adelic, ∃ r : U.points F, x * U.diagonal k r ∈ C := by
  have : IsTopologicalGroup U.adelic :=
    Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n U
  obtain ⟨C,hC,hc⟩ := steps_cover k _ (split_steps U k
    Conjectures.GeneralizedRamanujan.AdelicPolynomialCurve hu)
    (Conjectures.GeneralizedRamanujan.CompactLocalIntegers k F)
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨_,⟨r,rfl⟩,hr⟩ := hc x (Subgroup.mem_top x)
  exact ⟨r,hr⟩

def PointEscape : Prop :=
  ∀ g : ℕ → H.adelic, (∀ i j, i < j → ¬ repeats k P Λ K (g i) (g j)) →
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (γ : ℕ → P.rational k)
        (R U : GroupModel F n) (h : U.geom ≤ P.model.geom),
      R.geom < P.model.geom ∧ (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) ∧
      IsUnipotentRadicalOf U.geom R.geom ∧ SplitModel U ∧
      ∀ x : U.adelic, ∀ᶠ m in atTop,
        let y := (γ m).val * g (s m)
        y⁻¹ * P.transfer (adelicMap h x) * y ∈ K.group

lemma level_conjugation {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [T2Space A] [IsTopologicalGroup B] (L : BundleLevel A)
    (K : BundleLevel B) (p : A →* B) (hp : Continuous p) (y : ℕ → B)
    (h : ∀ x, ∀ᶠ m in atTop, (y m)⁻¹ * p x * y m ∈ K.group) (C : Set A) (hc : IsCompact C) :
    ∀ᶠ m in atTop, ∀ x ∈ C, (y m)⁻¹ * p x * y m ∈ K.group := by
  let f (m : ℕ) : A →* B := MonoidHom.mk' (fun x => (y m)⁻¹ * p x * y m)
    (by intro x z;rw [map_mul];group)
  have hf (m) : Continuous (f m) := (continuous_const.mul hp).mul continuous_const
  exact level_uniform L K f hf h C hc

include k in
lemma uniform_conjugation {U : GroupModel F n} (h : U.geom ≤ P.model.geom)
    (y : ℕ → H.adelic)
    (hl : ∀ x : U.adelic, ∀ᶠ m in atTop, (y m)⁻¹ * P.transfer (adelicMap h x) * y m ∈ K.group)
    (C : Set U.adelic) (hc : IsCompact C) :
    ∀ᶠ m in atTop, ∀ x ∈ C, (y m)⁻¹ * P.transfer (adelicMap h x) * y m ∈ K.group := by
  have : IsTopologicalGroup U.adelic :=
    Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n U
  have : IsTopologicalGroup H.adelic :=
    Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n H
  exact level_conjugation (base_level U k) K
    (P.transfer.toMulEquiv.toMonoidHom.comp (adelicMap h))
    (P.transfer.continuous.comp (adelicMap_continuous h)) y hl C hc

theorem point_zero (hs : PointEscape k P Λ K)
    (g : ℕ → H.adelic) (h : ∀ i j, i < j → ¬ repeats k P Λ K (g i) (g j)) :
    ∃ i, ∀ f : H.adelic → ℂ, PeriodicLevel (P.rational k) Λ.subgroup K.group f →
      InnerCuspidal k P f → f (g i) = 0 := by
  obtain ⟨s,_,γ,R,U,j,hR,hB,hU,hu,hl⟩ := hs g h
  obtain ⟨C,hC,hr⟩ := split_compact k U hu
  obtain ⟨m,hm⟩ := (uniform_conjugation k P K j (fun m => (γ m).val * g (s m)) hl C hC).exists
  have hd : DeepCusp k P K.group ((γ m).val * g (s m)) := by
    refine ⟨R,U,hR,hB,hU,j,fun x => ?_⟩
    obtain ⟨r,hr⟩ := hr x
    exact ⟨r,hm _ hr⟩
  refine ⟨s m,fun f hf hc => ?_⟩
  have he := hf.1 _ (γ m).property _ Λ.subgroup.one_mem (g (s m)) _ K.group.one_mem
  rw [mul_one,mul_one] at he
  exact he.symm.trans (deep_zero k P Λ K.group hf hc hd)
theorem point_support (hs : PointEscape k P Λ K) :
    ∃ C : Set H.adelic, IsCompact C ∧ ∀ f : H.adelic → ℂ,
      PeriodicLevel (P.rational k) Λ.subgroup K.group f →
      InnerCuspidal k P f → ∀ g, f g ≠ 0 →
      ∃ x ∈ P.rational k, ∃ z ∈ Λ.subgroup, ∃ c ∈ C, ∃ u ∈ K.group, g = x * z * c * u := by
  let S := {g | ∃ f : H.adelic → ℂ, PeriodicLevel (P.rational k) Λ.subgroup K.group f ∧
    InnerCuspidal k P f ∧ f g ≠ 0}
  have h (g : ℕ → H.adelic) (hg : ∀ m, g m ∈ S) :
      ∃ i j, i < j ∧ repeats k P Λ K (g i) (g j) := by
    by_contra! hn
    obtain ⟨m,hm⟩ := point_zero k P Λ K hs g hn
    obtain ⟨f,hf,hc,he⟩ := hg m
    exact he (hm f hf hc)
  obtain ⟨C,hC,hf⟩ := finite_escape _ S h
  refine ⟨C,hC.isCompact,fun f h₁ h₂ g h₃ => ?_⟩
  obtain ⟨y,hy,x,hx,z,hz,u,hu,he⟩ := hf g ⟨f,h₁,h₂,h₃⟩
  exact ⟨x,hx,z,hz,y,hy,u,hu,he⟩


variable {G : QuasiSplitModel F n}
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Z : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]

def EscapeAll : Prop :=
  ∀ K, PointEscape k (InnerPresentation.identity G.group) Z K ∧
    ∀ i (e : i ≠ I.neutral), PointEscape k (J i e) Z K

theorem finite_by_points (h : EscapeAll (G := G) k I J Z) :
    BundleFinite (G := G) k I J Z := by
  apply (Conjectures.GeneralizedRamanujan.UniformCuspSupport F n G k I J Z).mpr
  intro K
  obtain ⟨hs,hi⟩ := h K
  exact ⟨point_support k _ Z K hs,fun i e => point_support k _ Z K (hi i e)⟩


end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePoint73
