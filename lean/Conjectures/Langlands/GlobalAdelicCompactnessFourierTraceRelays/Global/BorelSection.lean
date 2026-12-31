import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Transversal

namespace LanglandsBCKit.GlobalInterfaces

/-! Measurable sections for countable discrete subgroups of second
countable groups. Select the first member of a countable family of
injectivity neighborhoods meeting a given orbit. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MeasureTheory TopologicalSpace
open scoped Pointwise
variable {G : Type*} [Group G] [MeasurableSpace G] (Γ : Subgroup G)

section

variable [MeasurableMul G] [Countable Γ]

theorem measurableImage {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet (project Γ '' s) := by
  change MeasurableSet (project Γ ⁻¹' (project Γ '' s))
  have e : project Γ ⁻¹' (project Γ '' s) = ⋃ γ : Γ, γ.val • s := by
    ext g
    constructor
    · rintro ⟨x, hx, h⟩
      exact Set.mem_iUnion.mpr ⟨⟨_, (projectEq Γ x g).mp h⟩,
        Set.mem_smul_set.mpr ⟨x, hx, inv_mul_cancel_right _ _⟩⟩
    · intro h
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp h
      obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hγ
      exact ⟨x, hx, (projectLeft Γ γ.property x).symm⟩
  rw [e]
  exact MeasurableSet.iUnion fun γ => hs.const_smul γ.val

theorem sectionOfCover (U : ℕ → Set G) (hu : ∀ n, MeasurableSet (U n))
    (hi : ∀ n, Set.InjOn (project Γ) (U n)) (hc : ⋃ n, U n = Set.univ) :
    Nonempty (Section Γ) := by
  let A := fun n => project Γ '' U n
  let B := disjointed A
  let S := ⋃ n, U n ∩ (project Γ ⁻¹' B n)
  have hm : MeasurableSet S := MeasurableSet.iUnion fun n =>
    (hu n).inter (measurableProject Γ (MeasurableSet.disjointed
      (fun i => measurableImage Γ (hu i)) n))
  have unique : Set.InjOn (project Γ) S := by
    intro g hg k hk he
    obtain ⟨i, hgi, hbi⟩ := Set.mem_iUnion.mp hg
    obtain ⟨j, hkj, hbj⟩ := Set.mem_iUnion.mp hk
    have eq : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (disjoint_disjointed A ne) hbi
        (show project Γ g ∈ B j from he.symm ▸ (show project Γ k ∈ B j from hbj))
    subst j
    exact hi i hgi hkj he
  have full (x : Base Γ) : ∃ g ∈ S, project Γ g = x := by
    obtain ⟨g, rfl⟩ := onto Γ x
    have hx : project Γ g ∈ ⋃ n, B n := by
      rw [show B = disjointed A from rfl, iUnion_disjointed]
      obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp hc g
      exact Set.mem_iUnion.mpr ⟨i, g, hi, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, hey⟩ := disjointed_le A i hi
    exact ⟨y, Set.mem_iUnion.mpr ⟨i, hy, (show project Γ y ∈ B i from hey.symm ▸ hi)⟩, hey⟩
  choose r hr hp using full
  have e (g : G) (hg : g ∈ S) : r (project Γ g) = g := unique (hr _) hg (hp _)
  refine ⟨r, hp, ?_, ?_⟩
  · intro E hE
    have eq : r ⁻¹' E = project Γ '' (S ∩ E) := by
      ext x
      exact ⟨fun h => ⟨r x, ⟨hr _, h⟩, hp _⟩,
        fun ⟨g, ⟨hg, h⟩, hh⟩ => (show r x ∈ E by rwa [← hh, e g hg])⟩
    rw [eq]
    exact measurableImage Γ (hm.inter hE)
  · have eq : Set.range r = S := Set.ext fun g =>
      ⟨fun ⟨x,h⟩ => h ▸ hr x, fun h => ⟨_, e g h⟩⟩
    rwa [eq]

end

section

variable [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology Γ]

omit [MeasurableSpace G] in
theorem injectiveNear (g : G) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ Set.InjOn (project Γ) U := by
  obtain ⟨V, hv, he⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  have one : (1 : G) ∈ V := by
    change (1 : Γ) ∈ (Subtype.val : Γ → G) ⁻¹' V
    rw [he]
    rfl
  have opn := hv.preimage (show Continuous (fun p : G × G => p.2 * p.1⁻¹) from
    continuous_snd.mul continuous_fst.inv)
  obtain ⟨U, W, hu, hw, gu, gw, h⟩ := isOpen_prod_iff.mp opn g g
    (by change g * g⁻¹ ∈ V; rwa [mul_inv_cancel])
  refine ⟨U ∩ W, hu.inter hw, ⟨gu, gw⟩, fun x hx y hy eq => ?_⟩
  let z : Γ := ⟨_, (projectEq Γ x y).mp eq⟩
  have hz : z ∈ (Subtype.val : Γ → G) ⁻¹' V := h (a := (x,y)) ⟨hx.1, hy.2⟩
  rw [he] at hz
  exact (mul_inv_eq_one.mp (congrArg Subtype.val (show z = 1 from hz))).symm

theorem borelSection [SecondCountableTopology G] [BorelSpace G] [Countable Γ] :
    Nonempty (Section Γ) := by
  choose U ho hmem hi using injectiveNear Γ
  obtain ⟨s, hs, hc⟩ := countable_cover_nhds (f := U) (fun x => (ho x).mem_nhds (hmem x))
  obtain ⟨g,hg,_⟩ := Set.mem_iUnion₂.mp (show (1 : G) ∈ ⋃ x ∈ s, U x by
    rw [hc]; exact Set.mem_univ _)
  obtain ⟨f, rfl⟩ := hs.exists_eq_range ⟨g, hg⟩
  rw [Set.biUnion_range] at hc
  exact sectionOfCover Γ _ (fun n => (ho (f n)).measurableSet) (fun n => hi (f n)) hc

end
end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
