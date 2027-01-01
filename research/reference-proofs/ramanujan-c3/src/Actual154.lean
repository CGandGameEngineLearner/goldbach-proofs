import Window154
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [MeasurableSpace (ModCenter G)] [BorelSpace (ModCenter G)]
  {μ : Measure (ModCenter G)} [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
  {π : G →* End ℂ V}
open scoped InnerProductSpace

theorem realize_diagonal (h : HasUnitaryCenter π) {x : V} (hx : x ≠ 0)
    (ho : IsOpen (K : Set G)) (hk : ∀ a ∈ K, π a x = x)
    {c : ModCenter G → ℝ} (hm : MemLp c 2 μ) (he : ∀ g : G, c ↑g = ‖diagonal π x g‖) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (R : Translation G E) (f : E) (b : Finset G → E),
      L2Norm R μ ∧ R.eval f = diagonal π x ∧
      (∀ s, R.eval (b s) = cut K s (diagonal π x)) := by
  obtain ⟨χ,hu,hχ⟩ := h
  have hf : ∀ g, ∀ a ∈ K, diagonal π x (g*a) = diagonal π x g := by
    intro g a ha
    rw [diagonal,diagonal,map_mul,mul_apply_eq_comp,hk _ ha]
  have hc : Cov χ (diagonal π x) := by
    intro g z
    rw [diagonal,diagonal,map_mul,mul_apply_eq_comp,hχ,map_smul,inner_smul_right]
  have h1 : diagonal π x 1 ≠ 0 := by
    rw [diagonal,map_one]
    exact inner_self_ne_zero.mpr hx
  obtain ⟨A⟩ := phase_exists ho hf hu hc h1
  obtain ⟨E,_,_,R,hn,hr⟩ := realization A μ
  obtain ⟨v,hv⟩ := hr _ (member A μ ho hf hc hm (fun g => (he g).symm.le))
  choose b hb using fun s => hr _ (member_cut A μ ho hf hc hm he s)
  exact ⟨E,_,_,R,v,b,hn,hv,hb⟩

#print axioms realize_diagonal
