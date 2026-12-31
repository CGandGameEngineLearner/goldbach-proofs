import Conjectures.TriangleLogSaving.Dc04.Common

open Finset
open scoped Classical
noncomputable section
namespace DR

private theorem affineSum {p d : ℕ} (hp : 0 < p) (hd : p.Coprime d)
    (x : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range p, f ((x + d*i) % p) = ∑ i ∈ range p, f i := by
  let g := fun i => (x + d*i) % p
  have hi : Set.InjOn g ↑(range p) := by
    intro i h j k e
    have he : x + d*i ≡ x + d*j [MOD p] := e
    exact ((he.add_left_cancel' x).cancel_left_of_coprime hd).eq_of_lt_of_lt
      (mem_range.mp h) (mem_range.mp k)
  have hg : (range p).image g = range p := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => mem_range.mpr
      (Nat.mod_lt _ hp)) ?_
    rw [card_image_of_injOn hi]
  exact (sum_image (f := f) hi).symm.trans (by rw [hg])

private theorem cycleEst {p d m : ℕ} (hp : 0 < p) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hc : ∀ x, ∑ i ∈ range p, f (x+d*i) = c) :
    |(∑ n ∈ range m, f n) - (m:ℝ)*c/p| ≤ 2*(d:ℝ)*p := by
  have hsum (u v : ℕ) : |∑ i ∈ range u, f (v+i)| ≤ (u:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := range u) (fun i _ => hf (v+i))
  have hshift (i : ℕ) (hi : i ∈ range p) :
      |(∑ n ∈ range m, f n) - ∑ n ∈ range m, f (n+d*i)| ≤ 2*(d:ℝ)*p := by
    have e := sum_range_add f m (d*i)
    rw [add_comm m, sum_range_add f, show (∑ n ∈ range m, f (d*i+n)) =
      ∑ n ∈ range m, f (n+d*i) from sum_congr rfl fun n _ => by rw [add_comm]] at e
    have hu := hsum (d*i) 0
    simp only [zero_add] at hu
    have hl : ((d*i:ℕ):ℝ) ≤ (d:ℝ)*p := by
      exact_mod_cast Nat.mul_le_mul_left d (mem_range.mp hi).le
    rw [abs_le] at hu ⊢
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hsum (d*i) m)
    constructor <;> linarith
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hshift)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm] at ht
  simp only [hc, sum_const, card_range, nsmul_eq_mul] at ht
  have hpr : (0:ℝ) < p := by positivity
  apply le_of_mul_le_mul_left _ hpr
  rw [← abs_of_pos hpr, ← abs_mul, abs_of_pos hpr, mul_sub, mul_div_cancel₀ _ hpr.ne']
  exact ht

private theorem zeroR {p d : ℕ} (hp : p.Prime) (hd : p.Coprime d) (x : ℕ) :
    ∑ i ∈ range p, rho p (x+d*i) = 0 := by
  let f := fun i : ℕ => (if i = 0 then (-1:ℝ) - 1/((p:ℝ)-1) else 0) + 1/((p:ℝ)-1)
  have e (n : ℕ) : rho p n = f (n % p) := by
    simp only [rho, f, Nat.dvd_iff_mod_eq_zero]
    split <;> ring
  simp_rw [e]
  rw [affineSum hp.pos hd, show (∑ i ∈ range p, f i) =
    -1 - 1/((p:ℝ)-1) + p*(1/((p:ℝ)-1)) by
      simp [f, sum_add_distrib, hp.pos]]
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
  ring

private theorem termMod {s : Finset ℕ} {b x y : ℕ} (hd : ∀ p ∈ s, p ∣ b)
    (h : x ≡ y [MOD b]) : term s x = term s y := by
  refine prod_congr rfl fun p hp => ?_
  simp only [rho, h.dvd_iff (hd p hp)]

private theorem offCycle {K b a : ℕ} {s : Finset ℕ} (hs : s ∈ mods K)
    {p : ℕ} (hp : p ∈ s) (hn : ¬ p ∣ b) (x : ℕ) :
    ∑ i ∈ range p, (if (x+b*prodP (s.erase p)*i) % b = a then
      term s (x+b*prodP (s.erase p)*i) else 0) = 0 := by
  let d := b*prodP (s.erase p)
  have hpp := of_mod hs hp
  have hd : p.Coprime d := by
    apply (hpp.coprime_iff_not_dvd.mpr hn).mul_right
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes hpp (of_mod hs (mem_of_mem_erase hq))).mpr
      (ne_of_mem_erase hq).symm
  have eq (i : ℕ) : x+d*i ≡ x [MOD d] := by simp [Nat.ModEq]
  have e (i : ℕ) : (x+d*i) % b = x % b := ((eq i).of_dvd (dvd_mul_right b _))
  have et (i : ℕ) : term s (x+d*i) = rho p (x+d*i)*term (s.erase p) x := by
    have ht := termMod (s := s.erase p) (fun q hq => dvd_mul_of_dvd_right
      (show q ∣ prodP (s.erase p) from dvd_prod_of_mem _ hq) b) (eq i)
    rw [← ht]
    exact (mul_prod_erase _ (fun q => rho q (x+d*i)) hp).symm
  change ∑ i ∈ range p, (if (x+d*i) % b = a then term s (x+d*i) else 0) = 0
  simp_rw [e, et]
  by_cases h : x % b = a
  · simp only [h, ite_true, ← sum_mul, zeroR hpp hd, zero_mul]
  · simp [h]

private theorem localEst {K b a m : ℕ} {s : Finset ℕ} (hs : s ∈ mods K)
    (hb : 1 ≤ b) (hb' : b ≤ K) (ha : a < b) :
    |(∑ n ∈ (range m).filter (fun n => n % b = a), term s n) -
      (m:ℝ)/b * (if s ⊆ b.primeFactors then term s a else 0)| ≤ 2*(K:ℝ)^2 := by
  let f := fun n : ℕ => if n % b = a then term s n else 0
  have hf (n : ℕ) : |f n| ≤ 1 := by
    unfold f
    split
    · exact term_bound hs n
    · simp
  rw [sum_filter]
  by_cases h : s ⊆ b.primeFactors
  · have hc (x : ℕ) : ∑ i ∈ range b, f (x+1*i) = term s a := by
      let g := fun j : ℕ => if j = a then term s a else 0
      have he (n : ℕ) : f n = g (n % b) := by
        unfold f g
        split
        · rename_i hn
          exact termMod (fun q hq => (Nat.mem_primeFactors.mp (h hq)).2.1)
            (hn.trans (Nat.mod_eq_of_lt ha).symm)
        · rfl
      simp_rw [he]
      rw [affineSum hb (Nat.coprime_one_right b)]
      simp [g, ha]
    rw [ite_eq_left h, div_mul_eq_mul_div]
    apply (cycleEst hb f _ hf hc).trans
    have : b ≤ K^2 := hb'.trans (Nat.le_self_pow (by decide) K)
    push_cast
    linarith [show (b:ℝ) ≤ (K:ℝ)^2 by exact_mod_cast this]
  · obtain ⟨p,hp,hpb⟩ := not_subset.mp h
    have hn : ¬p ∣ b := fun he => hpb (Nat.mem_primeFactors.mpr
      ⟨of_mod hs hp, he, by omega⟩)
    rw [ite_eq_right h, mul_zero]
    have he := cycleEst (m := m) (of_mod hs hp).pos f 0 hf (offCycle hs hp hn)
    rw [mul_zero, zero_div] at he
    apply he.trans
    have hle : b * prodP (s.erase p) * p ≤ K^2 := by
      rw [mul_assoc, show prodP (s.erase p)*p = prodP s from
        prod_erase_mul _ (fun q => q) hp, sq]
      exact Nat.mul_le_mul hb' (prodP_le hs)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)

private theorem mainEval {K b a : ℕ} (hb : 1 ≤ b) (hb' : b ≤ K) :
    (∑ s ∈ mods K, if s ⊆ b.primeFactors then term s a else 0) =
      if Nat.Coprime a b then (b:ℝ)/b.totient else 0 := by
  have hset : (mods K).filter (fun s => s ⊆ b.primeFactors) = b.primeFactors.powerset := by
    ext s
    rw [mem_filter, mem_powerset, and_iff_right_iff_imp]
    intro hs
    apply mem_filter.mpr
    constructor
    · apply mem_powerset.mpr
      intro p hp
      obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp (hs hp)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le, (Nat.le_of_dvd hb hd).trans hb'⟩, h⟩
    · exact (Nat.le_of_dvd hb ((prod_dvd_prod_of_subset _ _ (fun q => q) hs).trans
        b.prod_primeFactors_dvd)).trans hb'
  rw [← sum_filter, hset]
  unfold term
  rw [← prod_one_add (f := fun p => rho p a)]
  by_cases h : a.Coprime b
  · rw [ite_eq_left h]
    have he : (b.totient:ℝ) = b * ∏ p ∈ b.primeFactors, (1 - (p:ℝ)⁻¹) := by
      simpa using congrArg (fun q : ℚ => (q:ℝ)) b.totient_eq_mul_prod_factors
    rw [eq_div_iff (show (b.totient:ℝ) ≠ 0 by exact_mod_cast
      (Nat.totient_pos.mpr hb).ne'), he, mul_left_comm, ← prod_mul_distrib]
    suffices hh : ∀ p ∈ b.primeFactors, (1 + rho p a)*(1 - (p:ℝ)⁻¹) = 1 by
      rw [prod_eq_one hh, mul_one]
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hn : ¬p ∣ a := fun ha => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpp,ha,hd⟩ h
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [rho, ite_eq_right hn]
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith, show (p:ℝ) ≠ 0 by linarith]
    ring
  · rw [ite_eq_right h]
    obtain ⟨p,hp,ha,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩) (by simp [rho, ha])

theorem res_zero {K b a m : ℕ} (hk : 1 ≤ K) (hb : 1 ≤ b) (hb' : b ≤ K)
    (ha : a < b) :
    |(∑ n ∈ (range m).filter (fun n => n % b = a), approx K n) -
       (if Nat.Coprime a b then (m:ℝ)/b.totient else 0)| ≤ 20*(K:ℝ)^4 := by
  have he : (if Nat.Coprime a b then (m:ℝ)/b.totient else 0) =
      (m:ℝ)/b * ∑ s ∈ mods K, if s ⊆ b.primeFactors then term s a else 0 := by
    rw [mainEval hb hb']
    split
    · field_simp
    · simp
  unfold approx
  rw [sum_comm, he, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun s hs => localEst hs hb hb' ha).trans
  rw [sum_const, nsmul_eq_mul]
  have h1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h2 : ((mods K).card:ℝ) ≤ K := by exact_mod_cast mods_card K
  calc
    _ ≤ (K:ℝ)*(2*(K:ℝ)^2) := by gcongr
    _ = 2*(K:ℝ)^3 := by ring
    _ ≤ 20*(K:ℝ)^4 := by gcongr <;> norm_num

end DR
