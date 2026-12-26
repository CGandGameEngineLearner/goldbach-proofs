import Conjectures.ArxivProblems.HoweRigidTwo.OddClass

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Adapted from the joint-class and hit arguments, with an odd prescribed class. -/
section
open scoped BigOperators Classical
namespace RigidTwo.OddMoment
open JointBernoulli OldBernoulliClass OldJointClass OldIteration OldQuotient

variable {ι G H : Type*} [CommGroup G] [CommGroup H] [Fintype H]

theorem refine_mass (A : Finset ι) (p : ℝ) (b : ι → G) (b' : ι → H) (g : G)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hMarginal : ∀ i ∈ A,
      (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
        bernoulliWeight A (fun _ => p) J) ≤ 8 * p * mass A p b g) :
    ∃ h : H, mass A p b g / (Fintype.card H : ℝ) ≤
      mass A p (fun i => (b i, b' i)) (g, h) ∧
      ∀ i ∈ A,
        (∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, (b k, b' k)) = (g, h)),
          bernoulliWeight A (fun _ => p) J) ≤
        (8 * p * (Fintype.card H : ℝ)) * mass A p (fun i => (b i, b' i)) (g, h) := by
  let d : ℝ := Fintype.card H
  have hd : 0 < d := by
    change 0 < (Fintype.card H : ℝ)
    exact_mod_cast Fintype.card_pos
  have hAverage : ∃ h : H, mass A p b g / d ≤ mass A p (fun i => (b i, b' i)) (g, h) := by
    by_contra! hSmall
    have hlt : (∑ h : H, mass A p (fun i => (b i, b' i)) (g, h)) <
        ∑ _h : H, mass A p b g / d :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => hSmall h)
    rw [sum_joint_mass_eq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hlt
    change mass A p b g < d * (mass A p b g / d) at hlt
    rw [mul_comm d, div_mul_cancel₀ _ hd.ne'] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨h, hh⟩ := hAverage
  refine ⟨h, hh, ?_⟩
  intro i hi
  have hWeight (J : Finset ι) : 0 ≤ bernoulliWeight A (fun _ => p) J :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => hp))
      (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hp1))
  have hs : A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, (b k, b' k)) = (g, h)) ⊆
      A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g) := by
    intro J hJ
    obtain ⟨hJA, hiJ, hProd⟩ := Finset.mem_filter.mp hJ
    rw [← prod_mk_prod] at hProd
    exact Finset.mem_filter.mpr ⟨hJA, hiJ, congrArg Prod.fst hProd⟩
  calc
    _ ≤ ∑ J ∈ A.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
        bernoulliWeight A (fun _ => p) J :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun J _ _ => hWeight J)
    _ ≤ 8 * p * mass A p b g := hMarginal i hi
    _ ≤ _ := by
      have hMass := (div_le_iff₀ hd).mp hh
      change 8 * p * mass A p b g ≤
        (8 * p * d) * mass A p (fun i => (b i, b' i)) (g, h)
      rw [mul_assoc (8 * p) d, mul_comm d]
      exact mul_le_mul_of_nonneg_left hMass (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hp)

variable {ι G : Type*} [CommGroup G] [Fintype G]

theorem hit_or_near (B : Finset ι) (p : ℝ) (b : ι → G) (hp : 0 < p) (hp1 : p ≤ 1/2)
    (hlog : Real.log (Fintype.card G : ℝ) < p * B.card / 10)
    (L : ℕ) {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1) :
    ∃ g : G, (∃ J ⊆ B, Odd J.card ∧ (∏ i ∈ J, b i) = g) ∧
      ∀ (H : Type) [CommGroup H] [Fintype H] (D : ℝ), 0 < D →
        (B.card : ℝ) * (8*p*Fintype.card H) ≤ D/4 →
        (L : ℝ) * D * (8*p*Fintype.card H) ≤ 1/4 → (∀ h : H, h ^ L = 1) →
      ∀ (V : Type) [CommGroup V] [Fintype V] (π : V →* G × H), Function.Surjective π →
      ∀ (u : ι → V) (y : V) (E : ℝ), (∀ i ∈ B, (π (u i)).1 = b i) → π y = (g^L, 1) →
        (Fintype.card V : ℝ) *
          ((1-q)^B.card + Real.exp (-(q*(1-q)*E)/2)) <
        (Fintype.card (G × H) : ℝ) * (
          (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 8) ^ L) →
        (∃ J ⊆ B, J.Nonempty ∧ (∏ i ∈ J, u i) = y) ∨
        ∃ χ : AddChar (Additive V) ℂ,
          (∑ i ∈ B, ‖1 - χ (Additive.ofMul (u i))‖ ^ 2) < E ∧
          ∃ x : V, π x = 1 ∧ χ (Additive.ofMul x) ≠ 1 := by
  obtain ⟨g, hrep, hl, hmax⟩ := odd_near_high B b hp hp1 hlog
  refine ⟨g, hrep, ?_⟩
  intro H _ _ D hD hs hx he V _ _ π hπ u y E hu hy hgap
  let v (i : ι) := (π (u i)).2
  obtain ⟨h, hmass, hbound⟩ := refine_mass B p b v g hp.le (by linarith)
    (inclusion B b g hp.le hp1 hmax)
  have hi := power_mass B p hp.le (by linarith) (fun i => (b i, v i)) (g,h) L
    hD (by positivity : 0 ≤ 8*p*(Fintype.card H : ℝ)) hs hx (by
      intro i hi
      refine le_trans ?_ (hbound i hi)
      exact le_of_eq (Finset.sum_congr (by ext; simp) (fun _ _ => rfl)))
  rw [Prod.pow_mk, he, ← heq] at hi
  have hm : (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 8) ^ L ≤
      mass B q (fun i => (b i, v i)) (g^L,1) := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ L) hi
    have hj := div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)).trans hmass)
      (by norm_num : (0:ℝ) ≤ 2)
    exact le_trans (le_of_eq (by ring)) hj
  have hf : B.powerset.filter (fun K => (∏ i ∈ K, (b i, v i)) = (g ^ L, 1)) =
      B.powerset.filter (fun K => (∏ i ∈ K, π (u i)) = π y) := by
    ext K
    rw [Finset.mem_filter, Finset.mem_filter, hy]
    refine and_congr_right fun hK => ?_
    have hprod' : (∏ i ∈ K, (b i, v i)) = ∏ i ∈ K, π (u i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← hu i (Finset.mem_powerset.mp hK hi)]
    rw [hprod']
  unfold mass at hm
  by_cases hit : ∃ K ⊆ B, K.Nonempty ∧ (∏ i ∈ K, u i) = y
  · exact Or.inl hit
  right
  obtain ⟨χ, hχ, hker⟩ := obstruction π hπ B (fun _ => q) u y (q*(1-q)*E)
    (fun _ _ => ⟨hq.le, hq1.le⟩) hit (by
      rw [Finset.prod_const]
      refine hgap.trans_le (mul_le_mul_of_nonneg_left (le_trans hm ?_) (Nat.cast_nonneg _))
      refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
      refine Eq.trans ?_ (Eq.trans hf ?_) <;> ext <;> simp)
  unfold bernoulliEnergy at hχ
  rw [← Finset.mul_sum] at hχ
  exact ⟨χ, lt_of_mul_lt_mul_left hχ (mul_nonneg hq.le (sub_nonneg.mpr hq1.le)), hker⟩

end RigidTwo.OddMoment
end
