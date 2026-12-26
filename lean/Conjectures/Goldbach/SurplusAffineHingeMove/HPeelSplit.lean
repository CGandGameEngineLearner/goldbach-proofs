import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelChain
import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelRad
namespace NianAffineMove.Peel
open Finset
noncomputable section
open scoped Classical
variable {N m q p : ℕ} {P : Finset ℕ} {δ : ℝ}

lemma cut_eq (P : Finset ℕ) (p : ℕ) : P.erase p = above P p ∪ below P p := by
  ext t
  simp only [mem_erase,above,below,mem_union,mem_filter]
  constructor
  · rintro ⟨hne,ht⟩
    rcases lt_or_gt_of_ne hne with h|h
    · exact Or.inr ⟨ht,h⟩
    · exact Or.inl ⟨ht,h⟩
  · rintro (⟨ht,h⟩|⟨ht,h⟩)
    · exact ⟨h.ne',ht⟩
    · exact ⟨h.ne,ht⟩

lemma cut_disjoint (P : Finset ℕ) (p : ℕ) : Disjoint (above P p) (below P p) :=
  disjoint_left.mpr fun _ hv hw => (mem_filter.mp hv).2.not_ge (mem_filter.mp hw).2.le

lemma cut_wt (N : ℕ) (hp : p ∈ P) :
    wt N P = u N p + (wt N (above P p) + wt N (below P p)) := by
  change ∑ t ∈ P, u N t = _
  rw [← add_sum_erase _ _ hp, cut_eq, sum_union (cut_disjoint P p)]
  rfl

lemma Valid.dvd_range (V : Valid N m δ) {v : ℕ} (hd : v ∣ m) : v ∈ Icc 1 N :=
  mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd V.hm,(Nat.le_of_dvd V.hm hd).trans V.top⟩

lemma Valid.split (V : Valid N m δ) (hq : q ∈ m.primeFactors) (hp : p ∈ m.primeFactors.erase q)
    (hpq : p ≤ q) (hbig : Real.sqrt (Real.log N) < Real.log p) :
    ∃ v w : ℕ, q*(p*v*w) = m ∧ v.primeFactors = above (m.primeFactors.erase q) p ∧
      w.primeFactors = below (m.primeFactors.erase q) p := by
  let P := m.primeFactors.erase q
  let U := above P p
  let T := below P p
  have hP : P ⊆ m.primeFactors := erase_subset _ _
  have hU : U ⊆ m.primeFactors := (filter_subset _ P).trans hP
  have hT : T ⊆ m.primeFactors := (filter_subset _ P).trans hP
  have hrep : (rep m).primeFactors ⊆ T := by
    intro t ht
    obtain ⟨htm,hts⟩ := V.rep_factors ht
    have htp : t < p := lt_of_not_ge fun h =>
      (hts.trans_lt hbig).not_ge (log_cmp (V.factors (hP hp)).1 h)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(htp.trans_le hpq).ne,htm⟩,htp⟩
  let v := ∏ r ∈ U, r
  let w₀ := ∏ r ∈ T, r
  have hv : v.primeFactors = U :=
    Nat.primeFactors_prod (fun _ ht => Nat.prime_of_mem_primeFactors (hU ht))
  have hw₀ : w₀.primeFactors = T :=
    Nat.primeFactors_prod (fun _ ht => Nat.prime_of_mem_primeFactors (hT ht))
  have hr : rad m * rep m = m := Nat.mul_div_cancel' m.prod_primeFactors_dvd
  have hrad : rad m = q * (p * (v * w₀)) := by
    unfold rad
    rw [← mul_prod_erase _ _ hq, ← mul_prod_erase _ _ hp, cut_eq, prod_union (cut_disjoint _ _)]
  have hw : w₀ ≠ 0 := prod_ne_zero_iff.mpr fun _ ht =>
    (Nat.prime_of_mem_primeFactors (hT ht)).ne_zero
  have hre : rep m ≠ 0 := right_ne_zero_of_mul (hr.symm ▸ (show m ≠ 0 from Nat.ne_of_gt V.hm) :
    rad m * rep m ≠ 0)
  refine ⟨v, w₀ * rep m, ?_, hv, ?_⟩
  · rw [hrad] at hr
    exact (show q * (p*v*(w₀*rep m)) = q * (p * (v * w₀)) * rep m by ac_rfl).trans hr
  · rw [Nat.primeFactors_mul hw hre, hw₀,union_eq_left.mpr hrep]

end
end NianAffineMove.Peel
