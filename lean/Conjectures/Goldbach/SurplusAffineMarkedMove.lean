import Mathlib
import Conjectures.Goldbach.SurplusAffineHingeMove
import Conjectures.Goldbach.SurplusAffineMarkedHinge
import Conjectures.Goldbach.SurplusAffineMarkCost
import Conjectures.Goldbach.SurplusAffineMarks
import Conjectures.Goldbach.DivisorCountSubpower
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderCore

/- Joined Affine, marked shift. On the complement of the marked-square exceptional set use the marked hinge expansion at both cutoffs, aggregate the absolute errors with the totient weights and use the divisor estimate on the exception. -/
private noncomputable def amBox (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/2)⌋₊ ×ˢ
  (Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/3)⌋₊ ×ˢ Finset.Icc 1 ⌊Real.log N/Real.log 2⌋₊)

private noncomputable def amBad (N : ℕ) : Finset ℕ :=
  (amBox N).image (fun t => t.1^t.2.2 * t.2.1) ∪
  (amBox N).image (fun t => t.2.1^t.2.2 * t.1)

private lemma amBad_card (N : ℕ) : ((amBad N).card:ℝ) ≤
    2 * (N:ℝ)^((5:ℝ)/6) * (Real.log N/Real.log 2) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL := Real.log_natCast_nonneg N
  have hq : ((amBox N).card:ℝ) ≤
      (N:ℝ)^((1:ℝ)/2) * ((N:ℝ)^((1:ℝ)/3) * (Real.log N/Real.log 2)) := by
    simp only [amBox, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
    gcongr <;> exact Nat.floor_le (by positivity)
  have hcard : (amBad N).card ≤ (amBox N).card + (amBox N).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hcast : ((amBad N).card:ℝ) ≤ ((amBox N).card:ℝ) + (amBox N).card := by exact_mod_cast hcard
  rw [← mul_assoc, ← Real.rpow_add_of_nonneg (Nat.cast_nonneg N) (by norm_num) (by norm_num),
      show (1:ℝ)/2+1/3=5/6 by norm_num] at hq
  linarith

private lemma amExp {N k p : ℕ} (hp : 2 ≤ p) (hk : p ^ k ≤ N) :
    (k:ℝ) ≤ Real.log N / Real.log 2 := by
  have hpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2 : (2:ℝ)^k ≤ N := by exact_mod_cast (Nat.pow_le_pow_left hp k).trans hk
  have hh := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ hpos).mpr hh

private lemma amIn {a b k N : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h1 : a^2 ≤ N) (h2 : b^3 ≤ N) (h3 : (k:ℝ) ≤ Real.log N / Real.log 2) :
    a^k * b ∈ amBad N ∧ b^k * a ∈ amBad N := by
  have root (d j : ℕ) (hj : 0 < j) (hd : d^j ≤ N) :
      (d:ℝ) ≤ (N:ℝ)^((1:ℝ)/j) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity), Real.rpow_natCast]
    exact_mod_cast hd
  have hm : (a,b,k) ∈ amBox N := by
    simp only [amBox, Finset.mem_product, Finset.mem_Icc]
    have ha' := root _ _ (by decide : 0 < 2) h1
    have hb' := root _ _ (by decide : 0 < 3) h2
    norm_num only [Nat.cast_ofNat] at ha' hb'
    exact ⟨⟨ha,Nat.le_floor ha'⟩,⟨hb,Nat.le_floor hb'⟩,hk,Nat.le_floor h3⟩
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,b,k),hm,rfl⟩),
         Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b,k),hm,rfl⟩)⟩

private lemma amSimple {N m r : ℕ} (h4 : 4 ≤ N) (hm : 0 < m) (hmN : m ≤ N)
    (hgood : m ∉ amBad N) (hr : r.Prime) (hr3 : N < r^3) : ¬ r^2 ∣ m := by
  rintro ⟨b,rfl⟩
  have hb : 0 < b := Nat.pos_of_mul_pos_left hm
  have hbr : b < r := by
    by_contra! h
    exact (not_le_of_gt hr3) (calc
      r^3 = r^2*r := pow_succ _ _
      _ ≤ r^2*b := Nat.mul_le_mul_left _ h
      _ ≤ N := hmN)
  have hb3 : b^3 ≤ N := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hbr.le 2)).trans hmN
  have hr2 : r^2 ≤ N := (Nat.le_mul_of_pos_right _ hb).trans hmN
  have hk := amExp (by decide : 2 ≤ 2) (show 2^2 ≤ N from h4)
  exact hgood (amIn hr.pos hb (by decide : 0 < 2) hr2 hb3 hk).1

private lemma amLog {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (Real.log N)^k ≤ b*(N:ℝ)^s := by
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).def hb)
  obtain ⟨n,hn⟩ := exists_nat_gt x₀
  refine ⟨n,fun N hN => ?_⟩
  have ht := hx₀ (N:ℝ) (hn.le.trans (by exact_mod_cast hN))
  have hp := Real.rpow_nonneg (Nat.cast_nonneg N) s
  simp only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg hp,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) k)] at ht
  exact ht

private lemma amSmall {N : ℕ} {η σ T : ℝ} (hN : 1 < (N:ℝ)) (hη : 0 < η) (hσ : 1 ≤ σ)
    (hT : 0 < T) (hlog : (Real.log N)^3 ≤ (η*Real.log 2/(40*T)) * (N:ℝ)^((1:ℝ)/12)) :
    ((amBad N).card:ℝ) * (10*T*(N:ℝ)^((1:ℝ)/12)) ≤ η/2 * (σ * N / Real.log N ^ 2) := by
  have hp : 0 < (N:ℝ) := by linarith only [hN]
  have hL := Real.log_pos hN
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hpow : (N:ℝ)^((5:ℝ)/6) * (N:ℝ)^((1:ℝ)/12) * (N:ℝ)^((1:ℝ)/12) = N := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp,show (5:ℝ)/6+1/12+1/12=1 by norm_num,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_right (amBad_card N) (by positivity : 0 ≤ 10*T*(N:ℝ)^((1:ℝ)/12))).trans ?_
  rw [← mul_div_assoc (η/2),le_div_iff₀ (by positivity : (0:ℝ) < Real.log N ^ 2)]
  calc
    _ = (20*T*(N:ℝ)^((5:ℝ)/6)*(N:ℝ)^((1:ℝ)/12)/Real.log 2)*Real.log N^3 := by ring
    _ ≤ (20*T*(N:ℝ)^((5:ℝ)/6)*(N:ℝ)^((1:ℝ)/12)/Real.log 2)*
        ((η*Real.log 2/(40*T)) * (N:ℝ)^((1:ℝ)/12)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = η/2 * ((N:ℝ)^((5:ℝ)/6) * (N:ℝ)^((1:ℝ)/12) * (N:ℝ)^((1:ℝ)/12)) := by
      field_simp
      ring
    _ ≤ _ := by rw [hpow]; gcongr; exact le_mul_of_one_le_left hp.le hσ

private lemma amAggregate (N : ℕ) (X R : Finset ℕ) (P B h W : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (M η K a E : ℝ) (hM : 0 < M) (ha : 0 < a) (hE : 0 ≤ E) (haK : a + K*a = η/2)
    (hcost : (∑ r ∈ R, h r / (Nat.totient r:ℝ)) ≤ K)
    (hmark : ∀ r ∈ R, 0 < r ∧ 0 ≤ h r)
    (hP : ∀ x, 0 ≤ P x ∧ P x ≤ 1) (hB : ∀ x, 0 ≤ B x)
    (hF : ∀ g m, 0 ≤ F g m)
    (hX : ∀ x ∈ X, x ≤ N ∧ 0 < N-x)
    (hbad : ((amBad N).card:ℝ) * E ≤ η/2*M)
    (hcrude : ∀ m : ℕ, 0 < m → m ≤ N → W m ≤ E)
    (hgood : ∀ m : ℕ, 0 < m → m ≤ N → m ∉ amBad N →
      W m ≤ F 1 m + ∑ r ∈ R, h r * F r m)
    (hmove : ∀ g, g = 1 ∨ g ∈ R → (Nat.totient g:ℝ) *
      ((∑ x ∈ X, (P+B) x * F g (N-x))/M) ≤ a) :
    (∑ x ∈ X, P x * W (N-x)) / M ≤ η := by
  classical
  let D := (amBad N).image (fun m => N-m)
  have hpoint (x : ℕ) (hx : x ∈ X) :
      P x * W (N-x) ≤ ((P+B) x * F 1 (N-x) +
        ∑ r ∈ R, h r * ((P+B) x * F r (N-x))) + (if x ∈ D then E else 0) := by
    obtain ⟨hxN,hm⟩ := hX x hx
    have hmN := Nat.sub_le N x
    have hPB : 0 ≤ (P+B) x := add_nonneg (hP x).1 (hB x)
    by_cases hb : x ∈ D
    · rw [ite_eq_left hb]
      have h0 : 0 ≤ (P+B) x * F 1 (N-x) + ∑ r ∈ R, h r * ((P+B) x * F r (N-x)) := by
        exact add_nonneg (mul_nonneg hPB (hF _ _)) (Finset.sum_nonneg fun r hr =>
          mul_nonneg (hmark r hr).2 (mul_nonneg hPB (hF _ _)))
      exact (mul_le_mul_of_nonneg_left (hcrude _ hm hmN) (hP x).1).trans
        ((mul_le_of_le_one_left hE (hP x).2).trans (le_add_of_nonneg_left h0))
    · rw [ite_eq_right hb,add_zero]
      have hg : N-x ∉ amBad N := fun hh =>
        hb (Finset.mem_image.mpr ⟨N-x,hh,Nat.sub_sub_self hxN⟩)
      have h0 : 0 ≤ F 1 (N-x) + ∑ r ∈ R, h r * F r (N-x) := by
        exact add_nonneg (hF _ _) (Finset.sum_nonneg fun r hr => mul_nonneg (hmark r hr).2 (hF _ _))
      refine (mul_le_mul_of_nonneg_left (hgood _ hm hmN hg) (hP x).1).trans ?_
      refine (mul_le_mul_of_nonneg_right (show P x ≤ (P+B) x from le_add_of_nonneg_right (hB x)) h0).trans ?_
      rw [mul_add,Finset.mul_sum]
      exact add_le_add le_rfl (Finset.sum_le_sum fun r _ => le_of_eq (mul_left_comm _ _ _))
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul] at hsum
  have hsub : (X.filter (fun x => x ∈ D)).card ≤ (amBad N).card :=
    (Finset.card_le_card (show X.filter (fun x => x ∈ D) ⊆ D from
      fun _ hh => (Finset.mem_filter.mp hh).2)).trans Finset.card_image_le
  have herr := (mul_le_mul_of_nonneg_right (show ((X.filter (fun x => x ∈ D)).card:ℝ) ≤
    ((amBad N).card:ℝ) by exact_mod_cast hsub) hE).trans hbad
  have hmain : (∑ x ∈ X, (P+B) x * F 1 (N-x)) ≤ a*M := by
    apply (div_le_iff₀ hM).mp
    simpa only [Nat.totient_one,Nat.cast_one,one_mul] using hmove 1 (Or.inl rfl)
  have hweighted : (∑ r ∈ R, ∑ x ∈ X, h r * ((P+B) x * F r (N-x))) ≤ K*(a*M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost (mul_nonneg ha.le hM.le))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [← Finset.mul_sum]
    have ht : 0 < (Nat.totient r:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hmark r hr).1
    have hh := hmove r (Or.inr hr)
    rw [← mul_div_assoc,div_le_iff₀ hM] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (div_nonneg (hmark r hr).2 ht.le))
    rw [← mul_assoc,div_mul_cancel₀ _ ht.ne']
  rw [div_le_iff₀ hM]
  refine hsum.trans ((add_le_add (add_le_add hmain hweighted) herr).trans ?_)
  rw [← mul_assoc K,← add_mul,haK]
  exact le_of_eq (by ring)

private lemma amForm (hhg : (by
  classical
  exact
    ∀ (n : ℕ) (V : ℝ) (s : Finset ℕ) (h : ℕ → ℝ), 0 < n → 0 < V →
      (∀ r ∈ s, r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n) →
      let A : ℝ → ℕ → ℝ := fun W m => ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℝ) * max (Real.log (W/(d:ℝ))) 0
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (1 + ∑ r ∈ s.filter (fun r => r ∣ d), h r) * max (Real.log (V/(d:ℝ))) 0) =
      A V n - ∑ r ∈ s, h r * A (V/r) (n/r)))
    (N : ℕ) (c L V : ℝ) (h : ℕ → ℝ) (hn : 4 ≤ N) (hL : 0 < L) (hV : 0 < V) : (by
  classical
  exact
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let hinge : ℝ → ℕ → ℕ → ℝ := fun V g n => if g ∣ n then S (V/(g:ℝ)) U (n/g) else 0
    ∀ m : ℕ, 0 < m → m ≤ N → m ∉ amBad N →
      S V C m = hinge V 1 m - ∑ r ∈ A m, h r * hinge V r m) := by
  classical
  intro μ A C U t S hinge m hm hmN hgood
  let Q : ℝ → ℕ → ℝ := fun W n =>
    ∑ d ∈ n.divisors, μ d * max (Real.log (W/(d:ℝ))) 0
  have hmax (x : ℝ) : max (x/L) 0 = max x 0 / L := by
    simpa only [zero_div] using max_div_div_right hL.le x 0
  have hU (W : ℝ) (n : ℕ) : S W U n = Q W n / L := by
    unfold S U Q t
    simp only [mul_one, Finset.sum_div, hmax, ← mul_div_assoc]
  have hspec (r : ℕ) (hr : r ∈ A m) : r.Prime ∧ r ∣ m ∧ ¬ r^2 ∣ m := by
    obtain ⟨hrf,hr3,_⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hrf
    exact ⟨hrp,hrd,amSimple hn hm hmN hgood hrp hr3⟩
  have hmark : (∑ d ∈ m.divisors, μ d * (1 + ∑ r ∈ (A m).filter (fun r => r ∣ d), h r) *
      max (Real.log (V/(d:ℝ))) 0) = Q V m - ∑ r ∈ A m, h r * Q (V/r) (m/r) :=
    hhg m V (A m) h hm hV hspec
  have hone : hinge V 1 m = Q V m/L := by
    simp only [hinge,one_dvd,ite_true,Nat.cast_one,div_one,Nat.div_one,hU]
  have hrest : (∑ r ∈ A m, h r * hinge V r m) =
      (∑ r ∈ A m, h r * Q (V/r) (m/r))/L := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    dsimp only [hinge]
    rw [ite_eq_left (hspec r hr).2.1,hU,mul_div_assoc]
  rw [hone,hrest,← sub_div,← hmark,Finset.sum_div]
  unfold S
  refine Finset.sum_congr rfl fun d hd => ?_
  have heq : A d = (A m).filter (fun r => r ∣ d) := by
    have hdv := (Nat.mem_divisors.mp hd).1
    have hd0 := (Nat.pos_of_dvd_of_pos hdv hm).ne'
    ext r
    simp only [A, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpr,hrd,_⟩,hh⟩
      exact ⟨⟨⟨hpr,dvd_trans hrd hdv,hm.ne'⟩,hh⟩,hrd⟩
    · rintro ⟨⟨⟨hpr,_,_⟩,hh⟩,hrd⟩
      exact ⟨⟨hpr,hrd,hd0⟩,hh⟩
  dsimp only [C,t]
  rw [heq,hmax,mul_div_assoc]

private lemma amSingle (hmk : (by
  classical
  exact
    ∀ N n : ℕ, 1 ≤ n → n ≤ N →
      (n.primeFactors.filter fun r => N < r^3).card ≤ 2))
    (N : ℕ) (c V T : ℝ) (h : ℕ → ℝ) (h1 : 1 < (N:ℝ)) (hV : 0 < V) (hVN : V ≤ N)
    (hT : 0 < T) (htau : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ T*(n:ℝ)^((1:ℝ)/12))
    (hh : ∀ r : ℕ, r.Prime → (r:ℝ) ≤ (N:ℝ)^c → 0 ≤ h r ∧ h r ≤ 2) : (by
  classical
  exact
    let L := Real.log (N : ℝ)
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    ∀ m : ℕ, 0 < m → m ≤ N → |S V C m| ≤ 5*T*(N:ℝ)^((1:ℝ)/12)) := by
  classical
  intro L μ A C t S m hm hmN
  have hL : 0 < L := Real.log_pos h1
  have hC (d : ℕ) (hd : 0 < d) (hdN : d ≤ N) : |C d| ≤ 5 := by
    have hc : (A d).card ≤ 2 :=
      (Finset.card_le_card (show A d ⊆ d.primeFactors.filter (fun r => N < r^3) from by
        intro r hr
        obtain ⟨hr1,hr2,_⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨hr1,hr2⟩)).trans (hmk N d hd hdN)
    have hrh (r : ℕ) (hr : r ∈ A d) : 0 ≤ h r ∧ h r ≤ 2 := by
      obtain ⟨hrf,_,hcr⟩ := Finset.mem_filter.mp hr
      exact hh r (Nat.mem_primeFactors.mp hrf).1 hcr
    have h0 : 0 ≤ ∑ r ∈ A d, h r := Finset.sum_nonneg fun r hr => (hrh r hr).1
    have h2 := Finset.sum_le_card_nsmul (A d) h (2:ℝ) (fun r hr => (hrh r hr).2)
    rw [nsmul_eq_mul] at h2
    unfold C
    rw [abs_of_nonneg (add_nonneg zero_le_one h0)]
    linarith only [h2,show ((A d).card:ℝ) ≤ 2 by exact_mod_cast hc]
  have hterm (d : ℕ) (hd : d ∈ m.divisors) : |μ d * C d * max (t V d) 0| ≤ 5 := by
    have hdv := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdv hm
    have hdN := (Nat.le_of_dvd hm hdv).trans hmN
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd0)
    have hlog := Real.log_le_log (div_pos hV (zero_lt_one.trans_le hd1))
      ((div_le_self hV.le hd1).trans hVN)
    have ht : max (t V d) 0 ≤ 1 :=
      max_le ((div_le_iff₀ hL).mpr (by rw [one_mul]; exact hlog)) zero_le_one
    have hμ : |μ d| ≤ 1 := by
      unfold μ
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    rw [abs_mul,abs_mul,abs_of_nonneg (le_max_right (t V d) 0)]
    have hprod : |μ d| * |C d| ≤ 5 :=
      (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (hC d hd0 hdN)
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ht).trans hprod
  have hcnt : (m.divisors.card:ℝ) ≤ T*(N:ℝ)^((1:ℝ)/12) :=
    (htau m hm).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmN) (by norm_num)) hT.le)
  unfold S
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  linarith only [hcnt]

private lemma amDiff (A R : Finset ℕ) (h y z : ℕ → ℝ) (u v : ℝ)
    (hAR : A ⊆ R) (hh : ∀ r ∈ R, 0 ≤ h r)
    (hy : u = y 1 - ∑ r ∈ A, h r * y r) (hz : v = z 1 - ∑ r ∈ A, h r * z r) :
    |u-v| ≤ |y 1-z 1| + ∑ r ∈ R, h r * |y r-z r| := by
  rw [hy,hz,sub_sub_sub_comm,← Finset.sum_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun r => h r * |y r-z r|) hAR fun r hr _ => mul_nonneg (hh r hr) (abs_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hh r (hAR hr))]

private lemma amAll
    (hmove : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let hinge : ℝ → ℕ → ℕ → ℝ := fun V g n => if g ∣ n then S (V/(g:ℝ)) U (n/g) else 0
    ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^c →
      (Nat.totient g:ℝ) * br (P+B) (fun n => |hinge Y g n - hinge Z g n|) ≤ η))
    (hhg : (by
  classical
  exact
    ∀ (n : ℕ) (V : ℝ) (s : Finset ℕ) (h : ℕ → ℝ), 0 < n → 0 < V →
      (∀ r ∈ s, r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n) →
      let A : ℝ → ℕ → ℝ := fun W m => ∑ d ∈ m.divisors,
        (ArithmeticFunction.moebius d : ℝ) * max (Real.log (W/(d:ℝ))) 0
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (1 + ∑ r ∈ s.filter (fun r => r ∣ d), h r) * max (Real.log (V/(d:ℝ))) 0) =
      A V n - ∑ r ∈ s, h r * A (V/r) (n/r)))
    (hco : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    (∑ r ∈ (Finset.Icc 1 N).filter (fun r => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c),
      h r / (Nat.totient r:ℝ)) ≤ K₀))
    (hmk : (by
  classical
  exact
    ∀ N n : ℕ, 1 ≤ n → n ≤ N →
      (n.primeFactors.filter fun r => N < r^3).card ≤ 2))
    (htau : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε)
    (htwin : (6601:ℝ)/10000 < (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1)) : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    br P (fun n => |S Y C n - S Z C n|) ≤ η) := by
  classical
  intro δ hd hd' η hη
  obtain ⟨K,hK,n₀,hcost⟩ := hco δ hd hd'
  let a := η/(2*(1+K))
  have ha : 0 < a := by unfold a; positivity
  have haK : a + K*a = η/2 := by
    unfold a
    field_simp
  obtain ⟨T,hT,ht⟩ := htau (1/12) (by norm_num)
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨n₁,h₁⟩ := amLog (show (0:ℝ) < 1/12 by norm_num)
    (show 0 < η*Real.log 2/(40*T) by positivity) 3
  obtain ⟨e₀,he₀,hshift⟩ := hmove δ hd hd' a ha
  refine ⟨e₀,he₀,?_⟩
  intro ε he he' he0
  obtain ⟨n₂,h₂⟩ := hshift ε he he' he0
  refine ⟨max (max n₀ n₁) (max n₂ 4),?_⟩
  intro N hN hEven L c Y Z σ M lo X br μ A h C P t S
  have hn : 4 ≤ N := by omega
  have h1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < (N:ℝ) := by linarith only [h1]
  have hL : 0 < L := Real.log_pos h1
  have hY : 0 < Y := mul_pos (Real.sqrt_pos.mpr hp) (Real.exp_pos _)
  have hZ : 0 < Z := Real.rpow_pos_of_pos hp _
  have hYN : Y ≤ N := by
    have hexp : Real.exp (-3 * (Real.log L)^4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1.le))
  have hZN : Z ≤ N := Real.rpow_le_self_of_one_le h1.le (by linarith only [he'])
  have hσ : 1 ≤ σ := by
    unfold σ
    apply one_le_mul_of_one_le_of_one_le
    · linarith only [htwin]
    · apply Finset.one_le_prod₀
      intro p hh
      have h2 : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hh).2
      exact (one_le_div (by linarith only [h2] : 0 < (p:ℝ)-2)).mpr (by linarith only)
  have hs0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have hM : 0 < M := div_pos (mul_pos hs0 hp) (pow_pos hL 2)
  have hBad := amSmall h1 hη hσ hT (h₁ N (by omega))
  let R := (Finset.Icc 1 N).filter (fun r => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c)
  let U : ℕ → ℝ := fun _ => 1
  let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
  let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
  let hinge : ℝ → ℕ → ℕ → ℝ := fun V g n => if g ∣ n then S (V/(g:ℝ)) U (n/g) else 0
  let W := fun m : ℕ => |S Y C m - S Z C m|
  let F := fun g m : ℕ => |hinge Y g m - hinge Z g m|
  have hh (r : ℕ) (hrp : r.Prime) (hc : (r:ℝ) ≤ (N:ℝ)^c) : 0 ≤ h r ∧ h r ≤ 2 := by
    have hr0 : 0 < (r:ℝ) := by exact_mod_cast hrp.pos
    have hlog := Real.log_le_log hr0 hc
    rw [Real.log_rpow hp] at hlog
    have hl : Real.log r / L ≤ 1/2 :=
      (div_le_iff₀ hL).mpr (hlog.trans (mul_le_mul_of_nonneg_right (show c ≤ 1/2 from sub_le_self _ hd.le) hL.le))
    have hden : 0 < 1 - Real.log r/L := by linarith only [hl]
    exact ⟨(one_div_pos.mpr hden).le,(div_le_iff₀ hden).mpr (by linarith only [hl])⟩
  have hmark (r : ℕ) (hr : r ∈ R) : 0 < r ∧ 0 ≤ h r := by
    obtain ⟨_,hrp,_,hcr⟩ := Finset.mem_filter.mp hr
    exact ⟨hrp.pos,(hh r hrp hcr).1⟩
  have hcst : (∑ r ∈ R, h r / (Nat.totient r:ℝ)) ≤ K := hcost N (by omega) hEven
  have hP (x : ℕ) : 0 ≤ P x ∧ P x ≤ 1 := by unfold P; split <;> norm_num
  have hB (x : ℕ) : 0 ≤ B x := by unfold B; split <;> norm_num
  have hX (x : ℕ) (hx : x ∈ X) : x ≤ N ∧ 0 < N-x := by
    have hx' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    omega
  refine amAggregate N X R P B h W F M η K a (10*T*(N:ℝ)^((1:ℝ)/12)) hM ha
    (by positivity) haK hcst hmark hP hB (fun _ _ => abs_nonneg _) hX hBad ?_ ?_ ?_
  · intro m hm hmN
    have hy := amSingle hmk N c Y T h h1 hY hYN hT ht hh m hm hmN
    have hz := amSingle hmk N c Z T h h1 hZ hZN hT ht hh m hm hmN
    refine (abs_sub _ _).trans ((add_le_add hy hz).trans ?_)
    exact le_of_eq (by ring)
  · intro m hm hmN hgood
    have hAR : A m ⊆ R := by
      intro r hr
      obtain ⟨hrf,hr3,hcr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hrf
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.pos,(Nat.le_of_dvd hm hrd).trans hmN⟩,hrp,hr3,hcr⟩
    exact amDiff (A m) R h (fun r => hinge Y r m) (fun r => hinge Z r m) (S Y C m) (S Z C m)
      hAR (fun r hr => (hmark r hr).2)
      (amForm hhg N c L Y h hn hL hY m hm hmN hgood) (amForm hhg N c L Z h hn hL hZ m hm hmN hgood)
  · intro g hg
    have hspec : 1 ≤ g ∧ (g:ℝ) ≤ (N:ℝ)^c := by
      rcases hg with rfl|hgr
      · rw [Nat.cast_one]
        exact ⟨le_rfl,Real.one_le_rpow h1.le (by unfold c; linarith only [hd'])⟩
      · obtain ⟨_,hgp,_,hgc⟩ := Finset.mem_filter.mp hgr
        exact ⟨hgp.pos,hgc⟩
    exact h₂ N (by omega) hEven g hspec.1 hspec.2

theorem Conjectures.Goldbach.SurplusAffineMarkedMove : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Y := Real.sqrt N * Real.exp (-3 * (Real.log L)^4)
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    br P (fun n => |S Y C n - S Z C n|) ≤ η) := by
  exact amAll Conjectures.Goldbach.SurplusAffineHingeMove Conjectures.Goldbach.SurplusAffineMarkedHinge
    Conjectures.Goldbach.SurplusAffineMarkCost Conjectures.Goldbach.SurplusAffineMarks Conjectures.Goldbach.DivisorCountSubpower
    Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS.Goldbach.Linnik.twin_bounds.2.1
