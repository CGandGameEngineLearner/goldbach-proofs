import MonodromySpan138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2
open ModelSpace

abbrev Pack (m : ℕ) := (SL → (End ℂ (Fin m → ℂ))ˣ) × ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
def data (k : Kind m) : Pack m := (k.f,op m k.N)
def packed (B : DualFrame W (Fin m → ℂ)) (R : ℝ) : Set (Pack m) :=
  closure (data '' {k : Kind m | k ∈ good m R ∧ ∀ s, k.f s ∈ B.J})

theorem pack_compact (B : DualFrame W (Fin m → ℂ)) (R : ℝ) : IsCompact (packed B R) := by
  choose C hC using point_bound m R
  obtain ⟨a,ha⟩ := circle_bound R _ (nil_span m)
  have h := (isCompact_univ_pi (fun s => compact_ball m (C s))).prod
    (isCompact_closedBall (0 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) a)
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨k,⟨hk,_⟩,rfl⟩
  refine ⟨fun s _ => hC s k hk,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ha k hk

variable {R : ℝ} (x : packed B R)
theorem extend_closed {Y : Type} [TopologicalSpace Y] {f : Pack m → Y}
    {S : Set Y} (hs : IsClosed S) (hf : Continuous f)
    (h : ∀ k ∈ good m R, (∀ s, k.f s ∈ B.J) → f (data k) ∈ S) :
    f x.val ∈ S := by
  refine closure_minimal ?_ (hs.preimage hf) x.property
  rintro _ ⟨k,⟨hk,hi⟩,rfl⟩
  exact h k hk hi

theorem extend_eq {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : Pack m → Y}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k : Kind m, f (data k) = g (data k)) : f x.val = g x.val :=
  extend_closed x (isClosed_eq hf hg) continuous_id (fun k _ _ => h k)

#print axioms pack_compact
#print axioms extend_eq
