import Conjectures.ArxivProblems.HoweRigidTwo.OddMoment

/-! An odd representative without losing more than a factor four in
probability. Removing one coordinate also controls all conditional marginals. -/

open Finset
open scoped Classical BigOperators
namespace RigidTwo.OddMoment
open JointBernoulli OldBernoulliClass OldPrescription
noncomputable section

variable {ι G : Type*} [CommGroup G] {p : ℝ}

theorem erase_mass (B : Finset ι) (b : ι → G) (g : G) (hp : 0 ≤ p)
    (hp1 : p ≤ 1/2) {i : ι} (hi : i ∈ B) :
    mass (B.erase i) p b g ≤ 2 * mass B p b g := by
  have ha := mass_restrict (erase_subset i B) hp (by linarith : p ≤ 1) b g
  simp [sdiff_erase hi] at ha
  have h₀ : 0 ≤ mass (B.erase i) p b g :=
    sum_nonneg (fun _ _ => weight_nonneg _ hp (by linarith) _)
  linarith only [ha,mul_le_mul_of_nonneg_right hp1 h₀]

theorem inclusion (B : Finset ι) (b : ι → G) (g : G) (hp : 0 ≤ p)
    (hp1 : p ≤ 1/2) (hmax : ∀ g' : G, mass B p b g' ≤ 4*mass B p b g)
    (i : ι) (hi : i ∈ B) :
    (∑ J ∈ B.powerset.filter (fun J => i ∈ J ∧ (∏ k ∈ J, b k) = g),
      bernoulliWeight B (fun _ => p) J) ≤ 8 * p * mass B p b g := by
  rw [mass_containing_eq B p b g hi]
  calc
    _ ≤ p * (2 * mass B p b (g/b i)) :=
      mul_le_mul_of_nonneg_left (erase_mass _ _ _ hp hp1 hi) hp
    _ ≤ p * (2 * (4*mass B p b g)) := by gcongr; apply hmax
    _ = _ := by ring

variable [Fintype G]

theorem exists_high (B : Finset ι) (b : ι → G) (p : ℝ) :
    ∃ g : G, 1/(Fintype.card G : ℝ) ≤ mass B p b g ∧
      ∀ g' : G, mass B p b g' ≤ mass B p b g := by
  obtain ⟨g,_,hg⟩ := exists_max_image univ (mass B p b) univ_nonempty
  refine ⟨g,?_,fun g' => hg g' (mem_univ _)⟩
  have h := sum_le_sum hg
  rw [sum_mass_eq_one,sum_const,nsmul_eq_mul,card_univ,mul_comm] at h
  exact (div_le_iff₀ (by positivity)).mpr h

theorem odd_near_high (B : Finset ι) (b : ι → G) (hp : 0 < p) (hp1 : p ≤ 1/2)
    (hlog : Real.log (Fintype.card G : ℝ) < p * B.card / 10) :
    ∃ g : G, (∃ J ⊆ B, Odd J.card ∧ (∏ i ∈ J, b i) = g) ∧
      1/(Fintype.card G : ℝ)/4 ≤ mass B p b g ∧
      ∀ g' : G, mass B p b g' ≤ 4*mass B p b g := by
  obtain ⟨g,hm,hmax⟩ := exists_high B b p
  have hm' : 0 < mass B p b g := lt_of_lt_of_le (by positivity) hm
  obtain ⟨i,hi,hh⟩ := frequent B b g hp.le (by linarith) hm hlog
  have hh' := lt_of_lt_of_le (by positivity : 0 < p/2*mass B p b g) hh
  obtain ⟨J,hJ⟩ := nonempty_of_sum_ne_zero hh'.ne'
  obtain ⟨hJB,hij,hpJ⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hJB
  by_cases ho : Odd J.card
  · refine ⟨g,⟨J,hsub,ho,hpJ⟩,by linarith only [hm,hm'],?_⟩
    exact fun g' => (hmax g').trans (by linarith only [hm'])
  · rw [mass_containing_eq B p b g hi] at hh
    have hd : mass B p b g ≤ 4 * mass B p b (g/b i) := by
      have he := mul_le_mul_of_nonneg_left (erase_mass B b (g/b i) hp.le hp1 hi) hp.le
      apply le_of_mul_le_mul_left _ hp
      linarith only [hh,he]
    have hodd : Odd (J.erase i).card := by
      rw [← card_erase_add_one hij,Nat.odd_add_one,not_not] at ho
      exact ho
    refine ⟨g/b i,⟨J.erase i,(erase_subset i J).trans hsub,hodd,?_⟩,?_,fun g' => (hmax g').trans hd⟩
    · rw [prod_erase_eq_div hij,hpJ]
    · linarith only [hd,hm]

end
end RigidTwo.OddMoment
