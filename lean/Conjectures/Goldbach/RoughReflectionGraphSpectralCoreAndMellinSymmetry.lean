import Mathlib

namespace ClackyNarrow
open Finset ArithmeticFunction
noncomputable section
theorem prod_primes_props (m:ℕ) (S:Finset ℕ) (hs:S⊆m.primeFactors) :
    (∏ p ∈ S,p).primeFactors=S ∧ Squarefree (∏ p ∈ S,p) ∧ (∏ p∈S,p)∣m := by
  have hpr : ∀ p∈S,p.Prime := fun p hp=>Nat.prime_of_mem_primeFactors (hs hp)
  have hp := Nat.primeFactors_prod hpr
  refine ⟨hp,?_,?_⟩
  · have H := (∏ p∈S,p).squarefree_prod_primeFactors
    rw [hp] at H
    exact H
  · exact (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd m)
theorem mu_prod_primes (m:ℕ) (S:Finset ℕ) (hs:S⊆m.primeFactors) :
    (moebius (∏ p∈S,p):ℝ)=(-1:ℝ)^S.card := by
  obtain ⟨hp,hsq,_⟩ := prod_primes_props m S hs
  rw [moebius_apply_of_squarefree hsq]
  push_cast
  have h0 : (∏ p∈S,p)≠0 := hsq.ne_zero
  have H := (cardDistinctFactors_eq_cardFactors_iff_squarefree h0).mpr hsq
  change (∏ p∈S,p).primeFactors.card=cardFactors (∏ p∈S,p) at H
  rw [hp] at H
  rw [← H]
theorem moebius_powerset (m:ℕ) (hm:m≠0) (P:ℕ→Prop) [DecidablePred P] :
    (∑ d∈m.divisors.filter P,(moebius d:ℝ)) =
      ∑ S∈m.primeFactors.powerset, if P (∏ p∈S,p) then (-1:ℝ)^S.card else 0 := by
  classical
  rw [sum_filter]
  have hsum : (∑ d∈m.divisors, if P d then (moebius d:ℝ) else 0)=
      ∑ d∈m.divisors.filter Squarefree, if P d then (moebius d:ℝ) else 0 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hn
    have hs : ¬Squarefree d := by intro h; exact hn (mem_filter.mpr ⟨hd,h⟩)
    rw [moebius_eq_zero_of_not_squarefree hs]
    simp
  rw [hsum]
  symm
  apply sum_bij (fun S _ => ∏ p∈S,p)
  · intro S hS
    obtain ⟨_,hsq,hd⟩ := prod_primes_props m S (mem_powerset.mp hS)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm⟩,hsq⟩
  · intro S hS T hT h
    have H1 := (prod_primes_props m S (mem_powerset.mp hS)).1
    have H2 := (prod_primes_props m T (mem_powerset.mp hT)).1
    rw [h,H2] at H1
    exact H1.symm
  · intro d hd
    have hdiv := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    refine ⟨d.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono hdiv hm),?_⟩
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  · intro S hS
    rw [mu_prod_primes m S (mem_powerset.mp hS)]
end
end ClackyNarrow

namespace RoughReflection
open Finset ArithmeticFunction
noncomputable section

theorem spectral (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (d : V → ℝ)
      (C : Finset V) (lam W : ℝ) (hd : ∀ u ∈ C, 0 < d u) (_hl : 0 ≤ lam) :
      let WC : ℝ := ∑ u ∈ C, d u
      0 < WC → WC ≤ W →
      (∀ y : V → ℝ,
        |∑ u ∈ C, ∑ v ∈ C, y u * (A u v / Real.sqrt (d u * d v)) * y v| ≤
          lam * ∑ u ∈ C, (y u) ^ 2) →
      ∀ σ : V → ℝ, (∀ u : V, |σ u| = 1) →
        |∑ u ∈ C, ∑ v ∈ C, σ u * A u v * σ v| ≤ lam * WC ∧
        (|(∑ u : V, ∑ v : V, σ u * A u v * σ v) - (∑ u ∈ C, ∑ v ∈ C, σ u * A u v * σ v)| ≤ W - WC →
          |(∑ u : V, ∑ v : V, σ u * A u v * σ v) / W| ≤ lam * (WC / W) + (1 - WC / W)) := by
  classical
  dsimp only
  intro hWC hCW spec σ hs
  let y : V → ℝ := fun u=>σ u*Real.sqrt (d u)
  have hW : 0<W:=hWC.trans_le hCW
  have hσ (u:V) : (σ u)^2=1 := by have H:=hs u; rw [←sq_abs,H]; norm_num
  have hsum : (∑ u∈C,∑ v∈C,y u*(A u v / Real.sqrt (d u*d v))*y v) =
      ∑ u∈C,∑ v∈C,σ u*A u v*σ v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    dsimp [y]
    rw [Real.sqrt_mul (hd u hu).le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 (hd u hu)),ne_of_gt (Real.sqrt_pos.2 (hd v hv))]
  have hnorm : (∑ u∈C,(y u)^2)=∑ u∈C,d u := by
    apply sum_congr rfl
    intro u hu
    dsimp [y]
    rw [mul_pow,hσ,Real.sq_sqrt (hd u hu).le,one_mul]
  have H:=spec y
  rw [hsum,hnorm] at H
  refine ⟨H,?_⟩
  intro herr
  let X := ∑ u:V,∑ v:V,σ u*A u v*σ v
  let Y := ∑ u∈C,∑ v∈C,σ u*A u v*σ v
  change |Y|≤lam*(∑ u∈C,d u) at H
  change |X-Y|≤W-∑ u∈C,d u at herr
  change |X/W|≤lam*((∑ u∈C,d u)/W)+(1-(∑ u∈C,d u)/W)
  have H' : |X| ≤ lam*(∑ u∈C,d u)+(W-∑ u∈C,d u) := by
    calc
      _ = |Y+(X-Y)| := by congr 1; ring
      _ ≤ |Y|+|X-Y| := abs_add_le _ _
      _ ≤ _ := add_le_add H herr
  rw [abs_div,abs_of_pos hW]
  apply (div_le_iff₀ hW).2
  field_simp
  nlinarith only [H']

theorem cycle (N u₁ : ℕ) (f : ℕ → ℤ)
    (hN : 3 ≤ N) (hu : 0 < u₁) (huN : u₁ < N) (hdiv : 3 ∣ (2 * N - u₁))
    (h1 : f 1 = 1) (_hm : ∀ a b : ℕ, f (a * b) = f a * f b) (hf : ∀ n : ℕ, f n = 1 ∨ f n = -1) :
      let u₂ : ℕ := (2 * N - u₁) / 3
      let u₃ : ℕ := (N + u₁) / 3
      let u₄ : ℕ := N - u₁
      3 ∣ (N + u₁) ∧ 0 < u₂ ∧ 0 < u₃ ∧ 0 < u₄ ∧
      u₁ + 3 * u₂ = 2 * N ∧ 2 * u₂ + 2 * u₃ = 2 * N ∧
      3 * u₃ + u₄ = 2 * N ∧ 2 * u₄ + 2 * u₁ = 2 * N ∧
      (-(f 1 * f 3)) * (-(f 2 * f 2)) * (-(f 3 * f 1)) * (-(f 2 * f 2)) = 1 := by
  dsimp only
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  rcases hf 2 with h2|h2 <;> rcases hf 3 with h3|h3 <;> rw [h1,h2,h3] <;> norm_num

theorem mellin (F : ℝ → ℝ) (s w : ℝ) (h : ∀y:ℝ,F (1-y)=F y) :
      intervalIntegral (fun y : ℝ => F y * y ^ (s - 1) * (1 - y) ^ (w - s)) 0 1 MeasureTheory.volume =
        intervalIntegral (fun y : ℝ => F y * y ^ (w - s) * (1 - y) ^ (s - 1)) 0 1 MeasureTheory.volume := by
  have H := intervalIntegral.integral_comp_sub_left (fun y : ℝ=>F y*y^(s-1)*(1-y)^(w-s)) (a:=0) (b:=1) 1
  norm_num only [sub_self,sub_zero] at H
  rw [←H]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [h,show 1-(1-x)=x by ring]
  ring

theorem prod_powerset (S : Finset ℕ) (f : ℕ→ℝ) :
    (∏ p∈S,(1+f p))=∑ T∈S.powerset,∏ p∈T,f p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha,ih,sum_powerset_insert ha,add_mul,one_mul,mul_sum]
    congr 1
    apply sum_congr rfl
    intro T hT
    have h : a∉T := fun h=>ha ((mem_powerset.mp hT) h)
    rw [prod_insert h]

theorem singular (m : ℕ) (hm : 1 ≤ m) (ho : Odd m) :
      (∏ p ∈ m.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
        ∑ d ∈ m.divisors,
          (ArithmeticFunction.moebius d : ℝ) ^ 2 /
            (∏ p ∈ d.primeFactors, ((p : ℝ) - 2)) := by
  classical
  have h0 : m≠0:=by omega
  have hp2 : ∀p∈m.primeFactors,(2:ℝ)<p := by
    intro p hp
    have hpr:=Nat.prime_of_mem_primeFactors hp
    have hd:=Nat.dvd_of_mem_primeFactors hp
    have H : p≠2 := by intro h; rw [h] at hd; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    exact_mod_cast (show 2<p by have :=hpr.two_le; omega)
  have H : (∏p∈m.primeFactors,((p:ℝ)-1)/((p:ℝ)-2))=∏p∈m.primeFactors,(1+1/((p:ℝ)-2)) := by
    apply prod_congr rfl
    intro p hp
    field_simp [ne_of_gt (sub_pos.mpr (hp2 p hp))]
    ring
  rw [H, prod_powerset]
  have hsum : (∑ d∈m.divisors,(moebius d:ℝ)^2/(∏ p∈d.primeFactors,((p:ℝ)-2))) =
      ∑ d∈m.divisors.filter Squarefree,(moebius d:ℝ)^2/(∏ p∈d.primeFactors,((p:ℝ)-2)) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx hnx
    have hn : ¬Squarefree x := fun h=>hnx (mem_filter.mpr ⟨hx,h⟩)
    rw [moebius_eq_zero_of_not_squarefree hn]
    simp
  trans (∑ d∈m.divisors.filter Squarefree,(moebius d:ℝ)^2/(∏ p∈d.primeFactors,((p:ℝ)-2)))
  · apply sum_bij (fun S _=>∏ p∈S,p)
    · intro S hS
      obtain ⟨_,hsq,hd⟩ := ClackyNarrow.prod_primes_props m S (mem_powerset.mp hS)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,h0⟩,hsq⟩
    · intro S hS T hT hh
      have H1 := (ClackyNarrow.prod_primes_props m S (mem_powerset.mp hS)).1
      have H2 := (ClackyNarrow.prod_primes_props m T (mem_powerset.mp hT)).1
      rw [hh,H2] at H1
      exact H1.symm
    · intro x hx
      have hd:=Nat.dvd_of_mem_divisors (mem_filter.mp hx).1
      exact ⟨x.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono hd h0),Nat.prod_primeFactors_of_squarefree (mem_filter.mp hx).2⟩
    · intro S hS
      rw [(ClackyNarrow.prod_primes_props m S (mem_powerset.mp hS)).1,ClackyNarrow.mu_prod_primes m S (mem_powerset.mp hS)]
      have hsign : ((-1:ℝ)^S.card)^2=1 := by
        rw [←pow_mul, Nat.mul_comm S.card 2, pow_mul]
        norm_num
      rw [hsign]
      simp only [one_div,Finset.prod_inv_distrib]
  · exact hsum.symm

theorem periodic (c : ℕ→ℤ)
    (hs : ∀ n:ℕ,c n≠0 → n.Prime ∨ ∃k:ℕ,n=2^k)
    (hp : ∃N₀ P:ℕ,1≤P ∧ ∀n≥N₀,c (n+P)=c n) : ∃N₁:ℕ,∀n≥N₁,c n=0 := by
  obtain ⟨N₀,P,hP,hper⟩ := hp
  refine ⟨max N₀ 2,?_⟩
  intro n hn
  have hn0:N₀≤n:=le_trans (le_max_left _ _) hn
  have hn2:2≤n:=le_trans (le_max_right _ _) hn
  have hperiod : ∀ k:ℕ,c (n+k*P)=c n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←add_assoc,hper _ (by omega),ih]
  by_contra! hne
  have hval : c (n*(1+2*P))=c n := by convert hperiod (2*n) using 2; ring
  have hne' : c (n*(1+2*P))≠0 := by rwa [hval]
  rcases hs _ hne' with hpr|⟨k,hk⟩
  · rw [Nat.prime_mul_iff] at hpr
    rcases hpr with ⟨_,h⟩|⟨h,_⟩ <;> omega
  · have hd : 1+2*P ∣ 2^k := by rw [←hk]; exact dvd_mul_left _ _
    obtain ⟨l,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    cases l with
    | zero => simp at he; omega
    | succ l => rw [pow_succ] at he; omega

end
end RoughReflection

theorem Conjectures.Goldbach.RoughReflectionGraphSpectralCoreAndMellinSymmetry : (by
  classical
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (d : V → ℝ)
      (C : Finset V) (lam W : ℝ),
      (∀ u ∈ C, 0 < d u) → 0 ≤ lam →
      let WC : ℝ := ∑ u ∈ C, d u
      0 < WC → WC ≤ W →
      (∀ y : V → ℝ,
        |∑ u ∈ C, ∑ v ∈ C, y u * (A u v / Real.sqrt (d u * d v)) * y v| ≤
          lam * ∑ u ∈ C, (y u) ^ 2) →
      ∀ σ : V → ℝ, (∀ u : V, |σ u| = 1) →
        |∑ u ∈ C, ∑ v ∈ C, σ u * A u v * σ v| ≤ lam * WC ∧
        (|(∑ u : V, ∑ v : V, σ u * A u v * σ v) - (∑ u ∈ C, ∑ v ∈ C, σ u * A u v * σ v)| ≤ W - WC →
          |(∑ u : V, ∑ v : V, σ u * A u v * σ v) / W| ≤ lam * (WC / W) + (1 - WC / W))) ∧
    (∀ (N u₁ : ℕ) (f : ℕ → ℤ),
      3 ≤ N → 0 < u₁ → u₁ < N → 3 ∣ (2 * N - u₁) →
      f 1 = 1 → (∀ a b : ℕ, f (a * b) = f a * f b) → (∀ n : ℕ, f n = 1 ∨ f n = -1) →
      let u₂ : ℕ := (2 * N - u₁) / 3
      let u₃ : ℕ := (N + u₁) / 3
      let u₄ : ℕ := N - u₁
      3 ∣ (N + u₁) ∧ 0 < u₂ ∧ 0 < u₃ ∧ 0 < u₄ ∧
      u₁ + 3 * u₂ = 2 * N ∧ 2 * u₂ + 2 * u₃ = 2 * N ∧
      3 * u₃ + u₄ = 2 * N ∧ 2 * u₄ + 2 * u₁ = 2 * N ∧
      (-(f 1 * f 3)) * (-(f 2 * f 2)) * (-(f 3 * f 1)) * (-(f 2 * f 2)) = 1) ∧
    (∀ (F : ℝ → ℝ) (s w : ℝ), (∀ y : ℝ, F (1 - y) = F y) →
      intervalIntegral (fun y : ℝ => F y * y ^ (s - 1) * (1 - y) ^ (w - s)) 0 1 MeasureTheory.volume =
        intervalIntegral (fun y : ℝ => F y * y ^ (w - s) * (1 - y) ^ (s - 1)) 0 1 MeasureTheory.volume) ∧
    (∀ m : ℕ, 1 ≤ m → Odd m →
      (∏ p ∈ m.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
        ∑ d ∈ m.divisors,
          (ArithmeticFunction.moebius d : ℝ) ^ 2 /
            (∏ p ∈ d.primeFactors, ((p : ℝ) - 2))) ∧
    (∀ c : ℕ → ℤ,
      (∀ n : ℕ, c n ≠ 0 → n.Prime ∨ ∃ k : ℕ, n = 2 ^ k) →
      (∃ N₀ P : ℕ, 1 ≤ P ∧ ∀ n ≥ N₀, c (n + P) = c n) →
      ∃ N₁ : ℕ, ∀ n ≥ N₁, c n = 0)) := by
  classical
  exact ⟨RoughReflection.spectral,RoughReflection.cycle,RoughReflection.mellin,RoughReflection.singular,RoughReflection.periodic⟩
