import Conjectures.LanglandsBridges.Assembly.Core.Local
import Conjectures.LanglandsBridges.Assembly.AtLevel

open LiuSynthesis Conjectures.LanglandsBridges

namespace LiuAssembly
section
variable {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))]
  [DecidableEq I]
  (U : Set I) {A : Type} [AddCommGroup A] [Module ℂ A]
  (ρ : Representation ℂ (Adeles G K) A)
  (J X : U → Type) [∀ v, CommGroup (X v)]
  (a : ∀ v, J v → G v.val)
  (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ)
  (t : ∀ v, X v →* ℂˣ)

/-- One irreducible subquotient, one full-level vector, every good place,
every local fixed vector and every choice of coset representatives. -/
def Realizes : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P)
    (π : Representation ℂ (Adeles G K) P), Occurs ρ π ∧ CyclicSimple π ∧
    (∃ x : P, x ≠ 0 ∧ ∀ g ∈ level G K U, π g x = x) ∧
    ∀ v : U, Spherical (K v.val) (a v) (ev v)
      (fun h => π (RestrictedProduct.mulSingle K v.val h)) (t v)

variable (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)

/-- The level and subquotient are chosen before the finite set of tests.
The vectors need only be invariant one coordinate at a time. -/
def SolvableAtOneLevel : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (τ : Representation ℂ (Adeles G K) V), Occurs ρ τ ∧
    ∃ L : ∀ i, Subgroup (G i), (∀ i ∈ U, L i = K i) ∧
      (∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) ∧
      ∀ F : Finset (Σ v : U, J v), ∃ x : V, x ≠ 0 ∧
        (∀ i, ∀ k ∈ L i, τ (RestrictedProduct.mulSingle K i k) x = x) ∧
        ∀ z ∈ F, ∑ i, τ (RestrictedProduct.mulSingle K z.1.val (b z.1 z.2 i)) x =
          ev z.1 z.2 (t z.1) • x

theorem realize [∀ i, T2Space (G i)] (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hU : (Uᶜ).Finite)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (h : SolvableAtOneLevel G K U ρ J X ev t n b) :
    Realizes G K U ρ J X a ev t := by
  classical
  obtain ⟨V,iV,mV,τ,hτ,L,hgood,hbad,hF⟩ := h
  obtain ⟨E,hE,hmem,hprod⟩ := existsFixedSpace G K U ρ τ hτ hK hU L hgood hbad
  let g (v : U) (j : J v) (i : Fin (n v j)) := RestrictedProduct.mulSingle K v.val (b v j i)
  let T (v : U) := X v →* ℂˣ
  have hf := GlobalFunctorialityAllGoodPlaces (Adeles G K) A U ρ (level G K U)
    J n g (fun _ _ _ => 1) T T t (fun _ => id) ev
  obtain ⟨P,iP,mP,π,hπ,hirr,x,hx,hfix,hxev⟩ := hf.mpr
    ⟨V,iV,mV,τ,hτ,E,hE,by
      intro F
      obtain ⟨y,hy,hyfix,hyF⟩ := hF F
      have hyE := (hmem y).mpr hyfix
      exact ⟨y,hyE,hy,hprod y hyE,fun z hz => by simpa only [one_smul, g, id_eq] using hyF z hz⟩⟩
  refine ⟨P,iP,mP,π,hπ,hirr,⟨x,hx,hfix⟩,?_⟩
  intro v
  exact localAction G K v.val (hK v.val) π hπ.2.1 x
    (fun k hk => hfix _ (fixedSingle G K U v k hk)) (hirr x hx)
    (J v) (X v) (a v) (cover v) (n v) (b v) (hb v) (ev v) (t v)
    (fun j => by simpa only [one_smul, g, id_eq] using hxev v j)

/-- The reverse implication chooses the coordinate stabilizers inside the
initial compact open subgroups. This also handles the everywhere good case. -/
theorem solve (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    (h : Realizes G K U ρ J X a ev t) :
    SolvableAtOneLevel G K U ρ J X ev t n b := by
  obtain ⟨P,iP,mP,π,hπ,_,⟨x,hx,hfix⟩,hs⟩ := h
  let L (i : I) : Subgroup (G i) := {
    carrier := {k | k ∈ K i ∧ π (RestrictedProduct.mulSingle K i k) x = x}
    one_mem' := ⟨(K i).one_mem,by simp⟩
    mul_mem' := fun {k l} hk hl => ⟨(K i).mul_mem hk.1 hl.1, by
      rw [RestrictedProduct.mulSingle_mul, rep_mul, hl.2, hk.2]⟩
    inv_mem' := fun {k} hk => ⟨(K i).inv_mem hk.1, by
      rw [RestrictedProduct.mulSingle_inv]
      exact (congrArg (π (RestrictedProduct.mulSingle K i k)⁻¹) hk.2).symm.trans
        (by rw [← rep_mul, inv_mul_cancel, map_one]; rfl)⟩ }
  have hgood (i) (hi : i ∈ U) : L i = K i := by
    ext k
    exact ⟨fun h => h.1, fun hk => ⟨hk,hfix _ (fixedSingle G K U ⟨i,hi⟩ k hk)⟩⟩
  have hop : ∀ i, IsOpen (K i : Set (G i)) := Fact.out
  have ho (i) : IsOpen (L i : Set (G i)) := by
    have hcont := (hπ.2.1 x).comp_continuous (continuousOnLevel G K i)
    have ho' := (hop i).isOpenMap_subtype_val _ (hcont.isOpen_fiber x)
    have eq : (L i : Set (G i)) =
        Subtype.val '' {k : K i | π (RestrictedProduct.mulSingle K i k.val) x = x} := by
      ext k
      constructor
      · intro hk; exact ⟨⟨k,hk.1⟩,hk.2,rfl⟩
      · rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩
    rw [eq]
    exact ho'
  refine ⟨P,iP,mP,π,hπ,L,hgood,fun i _ => ⟨ho i,?_⟩,fun _ => ⟨x,hx,fun _ _ hk => hk.2,?_⟩⟩
  · exact (hK i).of_isClosed_subset ((L i).isClosed_of_isOpen (ho i)) (fun _ hk => hk.1)
  · rintro ⟨v,j⟩ _
    exact hs v x (fun k hk => hfix _ (fixedSingle G K U v k hk)) j _ _ (hb v j)

theorem realizes_iff [∀ i, T2Space (G i)] (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hU : (Uᶜ).Finite)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j)) :
    Realizes G K U ρ J X a ev t ↔ SolvableAtOneLevel G K U ρ J X ev t n b :=
  ⟨solve G K U ρ J X a ev t n b hK hb, realize G K U ρ J X a ev t n b hK hU cover hb⟩

end
end LiuAssembly
#print axioms LiuAssembly.realizes_iff
