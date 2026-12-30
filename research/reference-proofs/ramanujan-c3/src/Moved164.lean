import Slice164
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


variable {m : ℕ} [Group W]
namespace WeylAction
variable (P : WeylAction r W) (t : Fin r → Circle) (D : Lattice r →ₗ[ℤ] Lattice m)

def EffectiveModulo : Prop :=
  ∀ w, w ≠ 1 → ∃ (i : Fin r) (c : ℂ) (a : Lattice r),
    (fun x => coords (P.act w x) i) = c • powerFn a ∧ D a ≠ D (axis164 i)

omit [Fintype W] in
theorem dense_moved (he : P.EffectiveModulo D) (w : W) (hw : w ≠ 1) :
    Dense {u | P.act w (slice164 t D u) ≠ slice164 t D u} := by
  obtain ⟨i,c,a,hc,ha⟩ := he w hw
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨u,hu⟩
  by_contra hn
  have h : ∀ᶠ v in 𝓝 u, (c * frequency a t) * frequency (D a) v =
      (t i : ℂ) * frequency (D (axis164 i)) v := by
    filter_upwards [hU.mem_nhds hu] with v hv
    have hx : P.act w (slice164 t D v) = slice164 t D v :=
      Classical.byContradiction fun h => hn ⟨v,hv,h⟩
    have hy := congrFun hc (slice164 t D v)
    simp only [hx,Pi.smul_apply,smul_eq_mul,slice_freq,slice_coord,← mul_assoc] at hy
    exact hy.symm
  have hz : (t i : ℂ) * frequency (D (axis164 i)) u ≠ 0 := by
    rw [← slice_coord]
    exact (slice164 t D u i).ne_zero
  exact ha (character_local hz h).2
#print axioms dense_moved
