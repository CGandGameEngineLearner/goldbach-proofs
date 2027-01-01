import Conjectures.TriangleLogSaving.Mv04.MassPower
open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

variable {n m k e h : ℕ}

lemma smooth_pair (hk : 1 ≤ k) (he : 1 ≤ e) (hku : k ≤ U n)
    (heu : e ≤ U n) (hy : k*e ≤ Y n) : k*e ∈ mods n := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk he,hy⟩,?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with a | a
  · exact (Nat.le_of_dvd hk a).trans hku
  exact (Nat.le_of_dvd he a).trans heu

lemma mass_pair_eq (n h : ℕ) (hu : h ≤ U n) :
    (∑ m ∈ mods n, F h m * dens n m) =
      ∑ e ∈ Icc 1 h, vm e * ∑ k ∈ Icc 1 (min h (Y n/e)), mu k * dens n (k*e) := by
  simp_rw [F,sum_mul,mul_sum]
  rw [sum_sigma',sum_sigma']
  symm
  refine sum_bij (fun t _ => ⟨t.2*t.1,t.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨e,k⟩ hmem
    obtain ⟨he,hk⟩ := mem_sigma.mp hmem
    obtain ⟨he1,heh⟩ := mem_Icc.mp he
    obtain ⟨hk1,hkc⟩ := mem_Icc.mp hk
    obtain ⟨hkh,hky⟩ := le_min_iff.mp hkc
    have hme := smooth_pair hk1 he1 (hkh.trans hu) (heh.trans hu)
      ((Nat.le_div_iff_mul_le he1).mp hky)
    exact mem_sigma.mpr ⟨hme,mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.dvd_mul_right k e,(Nat.mul_pos hk1 he1).ne'⟩,hkh,by
        change k*e/k ≤ h
        rwa [Nat.mul_div_cancel_left e hk1]⟩⟩
  · rintro ⟨e,k⟩ ha ⟨f,i⟩ _ hh
    have hm : k*e = i*f := congrArg Sigma.fst hh
    have hki : k = i := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) hh
    subst i
    have hk := (mem_Icc.mp (mem_sigma.mp ha).2).1
    rw [Nat.eq_of_mul_eq_mul_left hk hm]
  · rintro ⟨m,k⟩ ha
    obtain ⟨hm,hk⟩ := mem_sigma.mp ha
    obtain ⟨hmp,hmy⟩ := mem_Icc.mp (mem_filter.mp hm).1
    obtain ⟨hd,hkh,heh⟩ := mem_filter.mp hk
    have hd' := Nat.dvd_of_mem_divisors hd
    have hkp := Nat.pos_of_mem_divisors hd
    have hep := Nat.div_pos (Nat.le_of_dvd hmp hd') hkp
    refine ⟨⟨m/k,k⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hep,heh⟩,
      mem_Icc.mpr ⟨hkp,le_min hkh ((Nat.le_div_iff_mul_le hep).mpr ?_)⟩⟩,?_⟩
    · rwa [Nat.mul_div_cancel' hd']
    · change (⟨k*(m/k),k⟩ : Σ _ : ℕ, ℕ) = ⟨m,k⟩
      rw [Nat.mul_div_cancel' hd']
  · rintro ⟨e,k⟩ hmem
    have hk := (mem_Icc.mp (mem_sigma.mp hmem).2).1
    change vm e * (mu k * dens n (k*e)) = mu k * vm (k*e/k) * dens n (k*e)
    rw [Nat.mul_div_cancel_left e hk]
    ring

lemma mass_single (hm : MobLaw n) (hn : 1 ≤ n) (hk : n ≤ k^12) :
    |T1 n k| ≤ 2 / Real.log n ^ 8 := by
  simpa using hm 1 k le_rfl hn hk

lemma density_split (hce : e.Coprime n) (he : IsPrimePow e) :
    (∑ i ∈ Icc 1 k, mu i * dens n (i*e)) =
    T1 n k / (e.totient:ℝ) +
      T1 (e.minFac*n) (k/e.minFac) / ((e:ℝ)*((e.minFac:ℝ)-1)^2) := by
  rw [← t3_inner_eq n k e he hce,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  unfold dens
  by_cases h : i.Coprime n
  · rw [ite_eq_left h,ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨h,hce⟩)]
    simp only [mu,div_eq_mul_inv,one_mul]
  · have hi : ¬ (i*e).Coprime n := fun ht => h (Nat.coprime_mul_iff_left.mp ht).1
    rw [ite_eq_right hi,ite_eq_right h,mul_zero]

lemma inner_mass (hm : MobLaw n) (hn : 2 ≤ n) (hk : n ≤ k^12)
    (he1 : 1 ≤ e) (hen : e ≤ n) :
    |vm e * ∑ i ∈ Icc 1 k, mu i * dens n (i*e)| ≤
      (6 / Real.log n ^ 8) * (vm e / (e.totient:ℝ)) := by
  have hv : 0 ≤ vm e := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hp : IsPrimePow e
  swap
  · have hz : vm e = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp
    simp [hz]
  by_cases hc : e.Coprime n
  swap
  · have hz (i : ℕ) : dens n (i*e) = 0 := by simp [dens,Nat.coprime_mul_iff_left,hc]
    simp only [hz,mul_zero,sum_const_zero,abs_zero]
    positivity
  have hp2 := (Nat.minFac_prime hp.ne_one).two_le
  have hmp : 2 ≤ (e.minFac:ℝ) := by exact_mod_cast hp2
  have hle := Nat.minFac_le he1
  have hepos : 0 < (e:ℝ) := by positivity
  have ht : 0 < (e.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr he1
  have hte : (e.totient:ℝ) ≤ e := by exact_mod_cast Nat.totient_le e
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [abs_mul,abs_of_nonneg hv,density_split hc hp]
  have h1 := mass_single hm (by omega) hk
  have h2 := hm e.minFac k (by omega) (hle.trans hen) hk
  have h3 : 2 * (e.minFac:ℝ) ≤ 4 * ((e.minFac:ℝ)-1)^2 := by
    nlinarith [sq_nonneg ((e.minFac:ℝ)-2)]
  have h4 : (2*(e.minFac:ℝ)/Real.log n^8)/((e:ℝ)*((e.minFac:ℝ)-1)^2)
      ≤ (4/Real.log n^8)/(e.totient:ℝ) := by
    have hx : 0 < (e.minFac:ℝ)-1 := by linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h3 ht.le,
      mul_le_mul_of_nonneg_right hte (sq_nonneg ((e.minFac:ℝ)-1))]
  refine le_trans (b:=vm e * ((2/Real.log n^8)/(e.totient:ℝ) +
      (4/Real.log n^8)/(e.totient:ℝ))) ?_ (le_of_eq (by ring))
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hv
  rw [abs_div,abs_div,abs_of_pos ht,abs_of_nonneg (show 0 ≤ (e:ℝ)*((e.minFac:ℝ)-1)^2 by positivity)]
  exact add_le_add (div_le_div_of_nonneg_right h1 ht.le)
    ((div_le_div_of_nonneg_right h2 (by positivity)).trans h4)

end MVFour
