import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (WallDom qRat mem_qRat)
open scoped Quaternion
namespace StepClosure
noncomputable section
private theorem closed (s : Finset ℕ) :
    (WallDom.axes s false).MarkClosed (WallDom.rat s).Valid := by
  have ad {A B : HMat ℕ} (a : (WallDom.rat s).Valid A)
      (b : (WallDom.rat s).Valid B) : (WallDom.rat s).Valid (A+B) := by
    refine ⟨⟨QMat.Rows.add a.1.1 b.1.1, ?_⟩, ?_⟩
    · intro i j hn
      by_contra h
      apply hn
      change A.mat i j + B.mat i j = 0
      rw [not_not.mp (fun ne => h (a.1.2 ne)), not_not.mp (fun ne => h (b.1.2 ne)), add_zero]
    · intro i j
      exact add_mem (a.2 i j) (b.2 i j)
  refine ⟨?_, fun a b => ad a b, fun a b => ad a b⟩
  refine ⟨⟨fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩, ?_⟩
  exact fun _ _ => zero_mem qRat

private theorem sqEntry (v : QRow ℕ) (i j : ℕ) :
    v.sq.mat i j = star (v () i) * v () j := by
  change (v.adj * v) i j = _
  simp [QMat.mul_apply_fintype]

private theorem pivot (v : QRow ℕ) (x : ℝ) (i j k : ℕ) :
    let A := x • v.sq
    A.mat j i * A.mat i k = A.mat i i * A.mat j k := by
  dsimp only
  simp only [HMat.mat_smul, QMat.smul_apply, sqEntry, smul_mul_assoc, mul_smul_comm]
  rw [mul_assoc, ← mul_assoc (v () i), Quaternion.self_mul_star, Quaternion.star_mul_self,
    Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul, mul_smul_comm]

private theorem steps (s : Finset ℕ) : (WallDom.rat s).MarkSteps (WallDom.rat s).Valid := by
  intro H h hs hn
  obtain ⟨_, v, q, _, hq, hv⟩ := hs
  have hv0 : ∃ i, v () i ≠ 0 := by
    by_contra! h0
    apply hn
    rw [hv]
    apply HMat.ext_apply
    intro i j
    simp only [HMat.mat_smul, QMat.smul_apply, sqEntry, h0, mul_zero, smul_zero,
      HMat.mat_zero, QMat.zero_apply]
  obtain ⟨i, hi⟩ := hv0
  obtain ⟨r, hr⟩ := mem_qRat.mp (show H.mat i i ∈ qRat from h.2 i i)
  have hd : (↑(r : ℝ) : ℍ) = H.mat i i := (Quaternion.coe_ratCast r).trans hr
  have hp : 0 < (r : ℝ) := by
    have he : (r : ℝ) = (q : ℝ) * Quaternion.normSq (v () i) := by
      apply Quaternion.coe_inj.mp
      rw [hd, hv, HMat.mat_smul, QMat.smul_apply, sqEntry, Quaternion.star_mul_self,
        ← Quaternion.coe_mul_eq_smul, Quaternion.coe_mul]
    rw [he]
    exact mul_pos (by exact_mod_cast hq) (lt_of_le_of_ne Quaternion.normSq_nonneg
      (Ne.symm (Quaternion.normSq_ne_zero.mpr hi)))
  let row : QRow ℕ := QMat.of (fun _ j => H.mat i j)
    ⟨Finset.univ,s,fun {_ _} e => ⟨Finset.mem_univ _,h.1.2 e⟩⟩
  have hh : row.sq = (r : ℝ) • H := by
    apply HMat.ext_apply
    intro j k
    rw [sqEntry, HMat.mat_smul, QMat.smul_apply, ← Quaternion.coe_mul_eq_smul, hd]
    change star (H.mat i j) * H.mat i k = _
    rw [H.star_apply, hv]
    exact pivot v (q : ℝ) i j k
  have rn : row ≠ 0 := by
    intro e
    have he : (↑(r : ℝ) : ℍ) = 0 := hd.trans (congrArg (fun z : QRow ℕ => z () i) e)
    have he' : (r : ℝ) = 0 := Quaternion.coe_inj.mp (he.trans Quaternion.coe_zero.symm)
    exact hp.ne' he'
  refine ⟨row, (r : ℝ)⁻¹, ⟨fun {_ _} n => h.1.2 n, fun _ j => h.2 i j, rn⟩,
    ⟨r⁻¹, Rat.cast_inv _⟩, inv_pos.mpr hp, ?_⟩
  rw [hh, inv_smul_smul₀ hp.ne']

end
end StepClosure
open StepClosure

theorem Conjectures.Bsd.ClosureVmarkMarkClosedSteps : (∀ s : Finset ℕ, (Conjectures.Bsd.SeedC04.WallDom.axes s false).MarkClosed (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid ∧ (Conjectures.Bsd.SeedC04.WallDom.axes s false).MarkSteps (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid) := by
  intro s
  exact ⟨closed s, steps s⟩
