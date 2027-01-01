import SplitCompact128
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)
variable (φ : SL →* B.G) (u : B.G)

def BThree : Prop :=
  ∃ (g u : B.G) (φ : SL →* B.G), g.val ∈ B.J ∧
    (∀ x : V, ∀ l : V →ₗ[ℂ] ℂ,
      IsCompact (closure (Set.range fun n : ℤ => l ((u.val ^ n).val x)))) ∧
    (∀ s, (φ s).val ∈ B.J) ∧ AlgebraicSL φ ∧ (∀ s, Commute u (φ s)) ∧
    Q.r D.frob = g * (u * φ (diagonal (D.half D.frob)⁻¹)) * g⁻¹

theorem compact_bthree (op : Q.openOrbit) (hz : Q.N = 0) (hi : D.degree.ker ≤ Q.r.ker)
    (hb : BThree Q) : UnitRoots (Q.r D.frob).val.val := by
  obtain ⟨g,b,ψ,_,hk,hj,ha,hc,hf⟩ := hb
  rw [split_compact Q ψ b op hz hi g hc hf hj ha]
  have hu : UnitRoots b.val.val :=
    compact_spectrum_roots ⟨b.val,1,one_pos,by rw [pow_one],hk⟩
  intro x hx z he
  let T := (g.val⁻¹).val
  have hn : T x ≠ 0 := by
    intro e
    apply hx
    have h := congrArg g.val.val e
    change g.val.val ((g.val⁻¹).val x) = _ at h
    rwa [← mul_apply_eq_comp,Units.mul_inv,one_apply_eq_self,map_zero] at h
  apply hu _ hn z
  have h := congrArg T he
  change T (g.val.val * b.val.val * T <| x) = T (z • x) at h
  rwa [← mul_apply_eq_comp,← mul_assoc,← mul_assoc,show T * g.val.val = 1 from
    Units.inv_mul g.val,one_mul,map_smul,mul_apply_eq_comp] at h

#print axioms compact_bthree
