import Conjectures.LanglandsBridges.Assembly.LeviTwist
import Conjectures.LanglandsBridges.Assembly.AllFixed
import Conjectures.LanglandsBridges.Assembly.Detect
namespace V1Assembly.TraceRoute
open MeasureTheory
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {Γ Δ J : Subgroup H} {f y : H → ℂ}

theorem allPlaceTwist (D : Constituent Δ J f y)
    (jo : IsOpen (J : Set H)) (jc : IsCompact (J : Set H)) (inc : Γ ≤ Δ)
    {L : Type} [CommGroup L] [TopologicalSpace L] [DiscreteTopology L] [IsMulTorsionFree L]
    (d : H →* L) (b : L →* ℂˣ) (hd : Continuous d) (rat : Γ ≤ d.ker)
    {P : Type} (Y : P → Type) [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) (u : ∀ i, Y i → H)
    (hu : ∀ i z, d (u i z) = 1) (zero : ∀ i, ZeroPeriod y (Y i) (μ i) (u i))
    {X : Type} [DecidableEq X] (G : X → Type) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    (K : ∀ i, Subgroup (G i)) [Fact (∀ i, IsOpen (K i : Set (G i)))]
    (U : Set X) (hc : ∀ i, IsCompact (K i : Set (G i)))
    (e : (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite) ≃ₜ* H)
    {S T : Type} [Group S] [Group T] (φ : S →* T)
    (Λ Ω : U → Type) [∀ i, AddCommGroup (Λ i)] [∀ i, Group (Ω i)] [∀ i, Fintype (Ω i)]
    (C : ∀ i : U, SatakeChart (G i.val) (Λ i) (Ω i) S T φ)
    (n : ∀ i : U, G i.val → ℕ) (r : ∀ i : U, ∀ a, Fin (n i a) → G i.val)
    (s : ∀ i : U, G i.val → ℂ)
    (reps : ∀ i a, (∀ x, x ∈ DoubleCoset.doubleCoset a (K i.val) (K i.val) ↔
      ∃ j, (r i a j)⁻¹*x ∈ K i.val) ∧
      (∀ j l, (r i a j)⁻¹*r i a l ∈ K i.val → j = l)) :
    let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
    let level := fun a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite =>
      (∀ i ∈ U, a i ∈ K i) ∧ (∀ i ∉ U, a i = 1)
    (∀ a, level a → e a ∈ J) →
    (∀ i : U, ∀ a x, ∑ j, y (x*e (loc i.val (r i a j))) = s i a * y x) →
    (∀ i : U, ∀ a, (b (d (e (loc i.val a))) : ℂ) * s i a = (C i).eval a (C i).z) →
    ∃ (h : H → ℂ) (ρ : Representation ℂ H (orbit h)) (v : orbit h),
      v.val = h ∧ v ≠ 0 ∧ (∀ g z x, (ρ g z).val x = z.val (x*g)) ∧
      (∀ z, IsLocallyConstant (fun g => ρ g z)) ∧
      (∀ z, z ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g z)) = ⊤) ∧
      (∀ M : Subgroup H, IsOpen (M : Set H) → FiniteDimensional ℂ (Invariants (orbit h) M)) ∧
      (∀ z ∈ orbit h, (∀ γ ∈ Γ, ∀ x, z (γ*x) = z x) ∧ SupportMod Δ z ∧
        ∀ i, ZeroPeriod z (Y i) (μ i) (u i)) ∧
      (∀ a, level a → ρ (e a) v = v) ∧
      ∀ i : U, let π := fun a => ρ (e (loc i.val a))
        (C i).Spherical (K i.val) π (C i).z ∧
        ∀ t, (C i).Spherical (K i.val) π t → ∀ x, Twisted (C i).frob (C i).source x →
          Twisted (C i).phi ((C i).torus t) (φ x * (C i).twist) := by
  classical
  intro loc level incl eig matchSat
  have fxl (i : U) (k : G i.val) (hk : k ∈ K i.val) : e (loc i.val k) ∈ J := by
    apply incl
    constructor
    · intro j _
      by_cases hj : j = i.val
      · subst j; simpa [loc] using hk
      simp [loc,hj]
    intro j hj
    have ne : j ≠ i.val := fun eq => hj (eq.symm ▸ i.property)
    simp [loc,ne]
  have deg (i : U) (k : G i.val) (hk : k ∈ K i.val) : d (e (loc i.val k)) = 1 := by
    have ft : ((J.map d) : Set L).Finite := (jc.image hd).finite_of_discrete
    let : Finite (J.map d) := ft
    let z : J.map d := ⟨_,⟨_,fxl i k hk,rfl⟩⟩
    by_contra hn
    exact (orderOf_pos z).ne' (IsMulTorsionFree.pow_right_injective hn
      ((congrArg Subtype.val (pow_orderOf_eq_one z)).trans (pow_zero _).symm))
  let I := Σ i : U, G i.val
  let N := fun t : I => n t.1 t.2
  let a := fun (t : I) (j : Fin (N t)) => e (loc t.1.val (r t.1 t.2 j))
  let m := fun t : I => d (e (loc t.1.val t.2))
  have da : ∀ t j, d (a t j) = m t := by
    rintro ⟨i,g⟩ j
    obtain ⟨k,hk,l,hl,eq⟩ := DoubleCoset.mem_doubleCoset.mp
      ((reps i g).1 (r i g j) |>.mpr ⟨j,by simp⟩)
    change d (e (loc i.val (r i g j))) = d (e (loc i.val g))
    rw [eq]
    simp only [map_mul,deg i k hk,deg i l hl,one_mul,mul_one]
  obtain ⟨h,⟨ρ,v,hv,nv,act,sm,irr,fix,lin⟩,adm,per,_,he⟩ :=
    degreeTwist D jo jc inc d b hd rat Y μ u hu zero N a m (fun t => s t.1 t.2)
      da (fun t => eig t.1 t.2)
  refine ⟨h,ρ,v,hv,nv,act,sm,irr,adm,per,fun a ha => fix _ (incl a ha),?_⟩
  intro i
  let τ := ρ.comp e.toMonoidHom
  have gen : Submodule.span ℂ (Set.range (fun g => τ g v)) = ⊤ := by
    rw [← top_le_iff,← irr v nv]
    apply Submodule.span_mono
    rintro _ ⟨g,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective g
    exact ⟨x,rfl⟩
  have eq (g : G i.val) : ∑ j, ρ (e (loc i.val (r i g j))) v = (C i).eval g (C i).z • v := by
    rw [← matchSat]
    simpa only [one_smul] using (lin (n i g) (a ⟨i,g⟩) (fun _ => 1) _).mp
      (fun x => by simpa only [one_mul] using he ⟨i,g⟩ x)
  have fx : ∀ k ∈ K i.val, ρ (e (loc i.val k)) v = v := fun k hk => fix _ (fxl i k hk)
  have sph : (C i).Spherical (K i.val) (fun g => ρ (e (loc i.val g))) (C i).z :=
    allFixedScalar G K i _ τ v (n i) (r i) (fun g => (C i).eval g (C i).z)
      ⟨(Fact.out : ∀ j, IsOpen (K j : Set (G j))) i.val,hc i.val⟩ (fun z => (sm z).comp_continuous e.continuous)
      gen (reps i) fx eq
  exact ⟨sph,((C i).identify _ _ v nv fx (n i) (r i) (reps i) sph).2⟩
#print axioms allPlaceTwist
end V1Assembly.TraceRoute
