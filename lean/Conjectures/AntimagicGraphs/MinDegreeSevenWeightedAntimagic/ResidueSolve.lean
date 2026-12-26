import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Tests

/-!
Solve the unsigned incidence system with a prescribed total over the field of
three elements. Masking the free coordinates gives an equivalent dual system.
-/

namespace WAM.CutWitness.Reserved

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

lemma coeff_edge_sum {u v : V} (huv : R.Residual u v) (h : V → ZMod 3) :
    (∑ z, h z * R.coeff z ⟨s(u, v), huv⟩) = h u + h v := by
  have ha : G.Adj u v := by
    have he : s(u, v) ∈ G.edgeFinset := (mem_sdiff.mp huv).1
    simpa using he
  have hne := ha.ne
  have ht (z : V) : h z * R.coeff z ⟨s(u, v), huv⟩ =
      (if z = u then h z else 0) + (if z = v then h z else 0) := by
    by_cases hz : z = u
    · subst z
      simp [coeff, hne]
    · by_cases hz' : z = v
      · subst z
        simp [coeff, hz]
      · simp [coeff, Sym2.mem_iff, hz, hz']
  simp_rw [ht, sum_add_distrib]
  simp

omit [DecidableEq V] in
def dualRow (mask d : V → ZMod 3) (q : ZMod 3) :
    ((V → ZMod 3) × ZMod 3) →ₗ[ZMod 3] ZMod 3 where
  toFun t := (∑ z, t.1 z * mask z * d z) - t.2 * q
  map_add' a b := by
    simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, add_mul, sum_add_distrib]
    ring
  map_smul' a b := by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd,
      RingHom.id_apply, mul_sub, mul_sum, mul_assoc]

theorem solve_free (d : V → ZMod 3) (t0 : ZMod 3) (free : V → Prop)
    (hs : ∀ (h : V → ZMod 3) (c : ZMod 3), R.Relates h c →
      (∀ v, free v → h v = 0) → (∑ v, h v * d v) = c * t0) :
    ∃ ξ : R.H → ZMod 3, (∑ i, ξ i) = t0 ∧ ∀ v, ¬ free v →
      (∑ i, R.coeff v i * ξ i) = d v := by
  classical
  let mask : V → ZMod 3 := fun z => if free z then 0 else 1
  let L := fun i : R.H => dualRow mask (fun z => R.coeff z i) 1
  let K := dualRow mask d t0
  have hker : (⨅ i, LinearMap.ker (L i)) ≤ LinearMap.ker K := by
    rintro ⟨h, c⟩ ht
    have hr : R.Relates (fun z => h z * mask z) c := by
      intro u v huv
      let i : R.H := ⟨s(u, v), huv⟩
      have hi := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ht i)
      change (∑ z, h z * mask z * R.coeff z i) - c * 1 = 0 at hi
      rw [← R.coeff_edge_sum huv (fun z => h z * mask z)]
      simpa only [mul_one] using sub_eq_zero.mp hi
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (hs _ c hr (fun v hv => by simp [mask, hv]))
  obtain ⟨ξ, hξ⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp
    (mem_span_of_iInf_ker_le_ker hker)
  have hu (h : V → ZMod 3) (c : ZMod 3) :
      (∑ i, ξ i * ((∑ z, h z * mask z * R.coeff z i) - c * 1)) =
      (∑ z, h z * mask z * d z) - c * t0 := by
    have hh := LinearMap.congr_fun hξ (h, c)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hh
    exact hh
  refine ⟨ξ, ?_, ?_⟩
  · simpa [sum_neg_distrib] using hu 0 1
  · intro v hv
    have he := hu (fun z => if z = v then 1 else 0) 0
    simpa [ite_mul, mask, hv, mul_comm] using he

theorem solve (d : V → ZMod 3) (t0 : ZMod 3)
    (hs : ∀ (h : V → ZMod 3) (c : ZMod 3), R.Relates h c →
      (∑ v, h v * d v) = c * t0) :
    ∃ ξ : R.H → ZMod 3, (∑ i, ξ i) = t0 ∧ ∀ v,
      (∑ i, R.coeff v i * ξ i) = d v := by
  obtain ⟨ξ, he, hv⟩ := R.solve_free d t0 (fun _ => False) (fun h c hr _ => hs h c hr)
  exact ⟨ξ, he, fun v => hv v id⟩

end WAM.CutWitness.Reserved
