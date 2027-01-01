import Geometric119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open GroupModel MvPolynomial Filter
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (U : GroupModel F n) {H N : GroupModel F n}
variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

def PolynomialAxis (s : Adeles F → U.adelic) : Prop :=
  Continuous s ∧ ∃ c : MatrixSlot n → Polynomial F, ∀ x v i, entriesInv (s x v).val i =
    (c i).eval₂ (Ramanujan.embedLocal v) (x v)

def Axes (S : Set (Adeles F → U.adelic)) (A : Subgroup U.adelic) : Prop :=
  S.Finite ∧ (∀ s ∈ S, PolynomialAxis U s ∧ ∀ t, s t ∈ A) ∧
    ∀ L : Subgroup U.adelic, (∀ s ∈ S, ∀ t, s t ∈ L) → A ≤ L

theorem polynomial_section (D : AdditiveLayer H N) (h : H.geom ≤ U.geom) :
    ∃ s : Adeles F → U.adelic, PolynomialAxis U s ∧ ∀ t,
      ∃ ht : s t ∈ C3.inside U H, quotientHom U k D ⟨s t,ht⟩ = Multiplicative.ofAdd t := by
  have law : CurveLaw := Conjectures.GeneralizedRamanujan.AdelicPolynomialCurve
  obtain ⟨s,hc,hs⟩ := law k F n U D.c (by
    intro K _ _ t
    obtain ⟨x,hx,he,_⟩ := D.lift K t
    exact ⟨x,geometricInclusion H U h hx,he⟩)
  refine ⟨s,⟨hc,D.c,hs⟩,fun t => ?_⟩
  have hlocal (v : Ramanujan.Place F) :
      (s t v).val ∈ H.localPoints v ∧ readPoint U k D.p (s t) v = t v := by
    let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    obtain ⟨x,hx,he,hp⟩ := D.lift (LocalField v) (t v)
    have eq : (s t v).val = x := matrix_unique fun i => (hs t v i).trans (he i).symm
    rw [readPoint_at,eq]
    exact ⟨hx,hp⟩
  refine ⟨fun v => (hlocal v).1,?_⟩
  exact congrArg Multiplicative.ofAdd (RestrictedProduct.ext _ _ fun v => (hlocal v).2)

theorem generate_step {A B : Type} [Group A] [Group B] {M : Subgroup A}
    (p : M →* B) (L : Subgroup A) (h : p.ker.map M.subtype ≤ L)
    (lift : ∀ b, ∃ y : M, y.val ∈ L ∧ p y = b) : M ≤ L := by
  intro x hx
  let z : M := ⟨x,hx⟩
  obtain ⟨y,hy,e⟩ := lift (p z)
  have hw : (y⁻¹*z).val ∈ L :=
    h ⟨_,show y⁻¹*z ∈ p.ker by rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel],rfl⟩
  have := L.mul_mem hy hw
  change (y*(y⁻¹*z)).val ∈ L at this
  rwa [mul_inv_cancel_left] at this

include k in
theorem axes_inside (h : H.geom ≤ U.geom) (hs : SplitModel H) :
    ∃ S, Axes U S (C3.inside U H) := by
  induction hs with
  | base A ha =>
    refine ⟨∅,Set.finite_empty,by simp,fun L _ g hg => ?_⟩
    have he : g = 1 := by
      apply RestrictedProduct.ext
      intro v
      apply Subtype.ext
      let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
      have hv : (g v).val ∈ A.points (LocalField v) := hg v
      rw [ha] at hv
      exact Subgroup.mem_bot.mp hv
    exact he.symm ▸ L.one_mem
  | ext A B D _ ih =>
    obtain ⟨T,ht,ha,hb⟩ := ih (D.sub.trans h)
    obtain ⟨s,hp,hl⟩ := polynomial_section U k D h
    have sub : C3.inside U B ≤ C3.inside U A := by
      intro x hx v
      exact localInclusion D.sub v (hx v)
    refine ⟨insert s T,ht.insert _,?_,?_⟩
    · intro z hz
      rcases hz with rfl|hz
      · exact ⟨hp,fun t => (hl t).choose⟩
      exact ⟨(ha z hz).1,fun t => sub ((ha z hz).2 t)⟩
    · intro L e
      apply generate_step (quotientHom U k D) L
      · rw [quotient_kernel]
        exact hb L fun z hz => e z (Set.mem_insert_of_mem _ hz)
      · intro b
        obtain ⟨hy,he⟩ := hl b.toAdd
        exact ⟨⟨_,hy⟩,e s (Set.mem_insert _ _) _,he⟩

include k in
theorem split_axes (hs : SplitModel U) : ∃ S, Axes U S ⊤ := by
  have he : C3.inside U U = ⊤ := top_unique (fun g _ v => (g v).property)
  rw [← he]
  exact axes_inside U k le_rfl hs

#print axioms split_axes
