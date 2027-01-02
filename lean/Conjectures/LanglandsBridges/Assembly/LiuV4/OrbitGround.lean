import Conjectures.LanglandsBridges.Assembly.LiuV4.ExtendIso
namespace LiuGlobalTransfer.Extension
open TMA EnvB
set_option maxHeartbeats 3000000
variable {F E : Type} [Field F] [Field E] [TopologicalSpace E] [IsTopologicalDivisionRing E]
  (e : B F →+* E) (L : IntermediateField F (B F))
noncomputable def orbitSpan : Subalgebra (ground e) (G F → E) :=
  Algebra.adjoin (ground e) (Set.range fun a : L => fun g : G F => e (g a.val))

theorem orbit_const (a : E) (ha : a ∈ ground e) :
    (fun _ : G F => a) ∈ orbitSpan e L :=
  (orbitSpan e L).algebraMap_mem (⟨a,ha⟩ : ground e)

theorem orbit_gen (a : B F) (ha : a ∈ L) :
    (fun g : G F => e (g a)) ∈ orbitSpan e L :=
  Algebra.subset_adjoin ⟨⟨a,ha⟩,rfl⟩

theorem orbit_ground [FiniteDimensional F L] [Algebra.IsSeparable F L] (x : E)
    (hx : (fun _ : G F => x) ∈ orbitSpan e L) : x ∈ ground e := by
  classical
  let W := L →ₐ[F] B F
  let : Fintype W := inferInstanceAs (Fintype (L →ₐ[F] B F))
  choose l hl using RadA.lifts L
  have tr (a : L) : (∑ w : W, e (w a)) ∈ ground e := by
    rw [← map_sum, ← trace_eq_sum_embeddings (K := F)]
    exact subset_closure (Set.mem_range_self (f := e.comp (algebraMap F (B F))) _)
  let P := fun z : G F → E => ∀ a : L, (∑ w : W, e (w a) * z (l w)) ∈ ground e
  have main : P (fun _ => x) := by
    let r : L →+* (G F → E) := RingHom.pi fun g => e.comp (g.toRingHom.comp L.val.toRingHom)
    have eq : orbitSpan e L = Algebra.adjoin (ground e) (r.range : Set (G F → E)) := rfl
    change (fun _ : G F => x) ∈ (orbitSpan e L).toSubmodule at hx
    rw [eq,Algebra.adjoin_eq_span] at hx
    generalize (fun _ : G F => x) = z at hx ⊢
    induction hx using Submodule.span_induction with
    | mem z hz =>
      have hh : Submonoid.closure (r.range : Set _) ≤ r.range.toSubmonoid := Submonoid.closure_le.mpr Set.Subset.rfl
      obtain ⟨b,rfl⟩ := hh hz
      intro a
      convert tr (a*b) using 1
      apply Finset.sum_congr rfl
      intro w _
      change e (w a) * e (l w b.val) = _
      rw [hl,map_mul,map_mul]
    | zero => intro a; simp
    | add z y _ _ hz hy =>
      intro a
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      exact add_mem (hz a) (hy a)
    | smul c z _ hz =>
      intro a
      simp only [Pi.smul_apply,Subfield.smul_def,smul_eq_mul]
      have m (w : W) := mul_left_comm (e (w a)) c.val (z (l w))
      simp_rw [m, ← Finset.mul_sum]
      exact mul_mem c.property (hz a)
  obtain ⟨a,ha⟩ := Algebra.trace_surjective F L 1
  have one : ∑ w : W, e (w a) = 1 := by
    rw [← map_sum, ← trace_eq_sum_embeddings (K := F),ha,map_one,map_one]
  simpa only [← Finset.sum_mul,one,one_mul] using main a
#print axioms orbit_ground
end LiuGlobalTransfer.Extension
