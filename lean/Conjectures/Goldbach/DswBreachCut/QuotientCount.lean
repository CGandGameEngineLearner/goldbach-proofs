import Conjectures.Goldbach.DswBreachCut.AffineProgression

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Refined
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open DswBreach.Duplicates FruitG1.CommonEnergy
variable {C₁ : F[X]} {m t A : ℕ} {ι : Type} {L : ι → F[X]} {S : Finset ι}


/- A second restriction on the quotient of C times the inverse residue.
   Keeping this restriction saves a full degree k in the average. -/
omit [Fintype F] in
lemma quotient_dvd {p : Point ι F n} (hm : (L p.1).Monic)
    (hp : L p.1 ∣ p.2.2.val*p.2.1.val-h) :
    C₁ ∣ above L C₁ p*p.2.2.val - (-(remdet L C₁ h p / L p.1)) := by
  have he := EuclideanDomain.mul_div_cancel' hm.ne_zero (remdet_dvd (C₁ := C₁) hp)
  have hr : C₁*p.2.1.val = res L C₁ p + L p.1*above L C₁ p := by
    rw [res,Duplicates.above,modByMonic_eq_sub_mul_div,sub_add_cancel]
  obtain ⟨v,hv⟩ := hp
  refine ⟨v,mul_left_cancel₀ hm.ne_zero ?_⟩
  rw [sub_neg_eq_add,mul_add,he,remdet]
  linear_combination C₁*hv - p.2.2.val*hr

def good (S : Finset ι) (L : ι → F[X]) (C₁ h : F[X]) (n d m : ℕ) :=
  (samples S L C₁ h n d m).filter fun p => remdet L C₁ h p ≠ 0

def indices (S : Finset ι) (L : ι → F[X]) (C₁ h x : F[X]) (m : ℕ) :=
  (box F m).sigma fun y => S.filter fun i => x*y-h*C₁ ≠ 0 ∧ L i ∣ x*y-h*C₁

lemma indices_bound {x : M F d} (ht : d+m ≤ t) (hh : (h*C₁).natDegree ≤ t)
    (hb : ∀ w : F[X], w ≠ 0 → w.natDegree ≤ t → (S.filter fun i => L i ∣ w).card ≤ A) :
    (indices S L C₁ h x.val m).card ≤ Fintype.card F^m * A := by
  rw [indices,card_sigma,← card_box]
  refine sum_le_card_nsmul _ _ A ?_
  intro y hy
  by_cases he : x.val*y-h*C₁ = 0
  · simp [he]
  apply le_trans (b := (S.filter fun i => L i ∣ x.val*y-h*C₁).card)
  · exact card_le_card fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩
  apply hb _ he
  refine (natDegree_sub_le _ _).trans (max_le ?_ hh)
  refine natDegree_mul_le.trans (le_trans (Nat.add_le_add x.property.2.le ?_) ht)
  by_cases h₀ : y = 0
  · simp [h₀]
  exact ((natDegree_lt_iff_degree_lt h₀).mpr (mem_degreeLT.mp (mem_box.mp hy))).le

lemma fixed_count (hl : ∀ i ∈ S, L i ∈ M F n) (hc : C₁ ∈ M F k)
    (ht : d+m ≤ t) (hh : (h*C₁).natDegree ≤ t)
    (hb : ∀ w : F[X], w ≠ 0 → w.natDegree ≤ t → (S.filter fun i => L i ∣ w).card ≤ A)
    (x : M F d) :
    ((good S L C₁ h n d m).filter fun p => p.2.2.val = x.val).card ≤
      Fintype.card F^m * A * (solutions C₁ x.val 0).card := by
  let f := fun p : Point ι F n => (⟨res L C₁ p,p.1⟩ : Σ _ : F[X], ι)
  let g := fun p : Point ι F n => above L C₁ p
  let U := fun i : Σ _ : F[X], ι =>
    (solutions C₁ x.val (-((x.val*i.1-h*C₁)/L i.2))).image Subtype.val
  apply le_trans _ (Nat.mul_le_mul_right _ (indices_bound (x := x) ht hh hb))
  refine fibre_upper _ _ f g U _ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    obtain ⟨he,hn⟩ := mem_filter.mp hp
    rw [← hx]
    exact mem_sigma.mpr ⟨mem_box.mpr (valid he).2.2.2,
      mem_filter.mpr ⟨(valid he).1,hn,remdet_dvd (valid he).2.1⟩⟩
  · intro p hp
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    have he := (mem_filter.mp hp).1
    have hv : g p ∈ V F C₁.natDegree := by rw [hc.2];exact mem_box.mp (high_mem hl hc he)
    refine mem_image.mpr ⟨⟨_,hv⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [← hx]
    exact quotient_dvd (hl p.1 (valid he).1).1 (valid he).2.1
  · intro p hp q hq he hg
    exact point_inj hc.1.ne_zero (congrArg (fun i : Σ _ : F[X], ι => i.2) he)
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) (congrArg Sigma.fst he) hg
  exact fun i _ => card_image_le.trans (ShortProduct.to_zero ..)


lemma regular (hl : ∀ i ∈ S, L i ∈ M F n) (hc : C₁ ∈ M F k)
    (ht : d+m ≤ t) (hh : (h*C₁).natDegree ≤ t) (hB : (monicDivisors C₁).card ≤ B)
    (hb : ∀ w : F[X], w ≠ 0 → w.natDegree ≤ t → (S.filter fun i => L i ∣ w).card ≤ A) :
    (good S L C₁ h n d m).card ≤
      Fintype.card F^m * A * (B * Fintype.card F^d) := by
  have ha : (∑ x : M F d, (solutions C₁ x.val 0).card) ≤ B * Fintype.card F^d := by
    have hx := (ShortProduct.homogeneous hc.1 d).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hB) (by positivity))
    exact_mod_cast hx
  let f := fun p : Point ι F n => p.2.2.val
  have hu : ∀ p ∈ good S L C₁ h n d m, f p ∈ Duplicates.monics F d := by
    intro p hp
    have he := (valid (mem_filter.mp hp).1).2.2.1
    exact mem_image.mpr ⟨⟨_,he⟩,mem_univ _,rfl⟩
  rw [card_eq_sum_card_fiberwise hu,Duplicates.monics,sum_image Subtype.val_injective.injOn]
  apply (sum_le_sum fun x _ => fixed_count hl hc ht hh hb x).trans
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ ha

theorem sample_count (hl : ∀ i ∈ S, L i ∈ M F n) (hc : C₁ ∈ M F k)
    (ht : d+m ≤ t) (hh : (h*C₁).natDegree ≤ t) (hh₀ : h ≠ 0)
    (hB : (monicDivisors (h*C₁)).card ≤ B) (hB' : (monicDivisors C₁).card ≤ B)
    (hb : ∀ w : F[X], w ≠ 0 → w.natDegree ≤ t → (S.filter fun i => L i ∣ w).card ≤ A) :
    (samples S L C₁ h n d m).card ≤
      B * (Fintype.card F^k * S.card) + Fintype.card F^m * A * (B * Fintype.card F^d) := by
  rw [← card_filter_add_card_filter_not (s := samples S L C₁ h n d m)
    (p := fun p => remdet L C₁ h p = 0)]
  exact Nat.add_le_add (exact_count hl hc hh₀ hB d m) (regular hl hc ht hh hB' hb)

end DswBreach.Refined
