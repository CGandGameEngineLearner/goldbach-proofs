import Mathlib

open Finset

theorem Conjectures.Goldbach.StrictSourceApSplit : (∀ {N s : ℕ}, 4 ≤ N → s ∈ (Finset.Icc 2 N).filter (fun s => s.Prime ∧ N < s^6 ∧ s^5 ≤ N) →
  let h : ℝ → ℝ := fun x => (-1633/192 : ℝ)*x + (4805/192 : ℝ)*x^2 + (-733/24 : ℝ)*x^3 + (625/48 : ℝ)*x^4
  let arithmeticWeight : ℕ → ℝ := fun b => ∑ d ∈ b.divisors, (ArithmeticFunction.moebius d : ℝ) * h (Real.log ((b / d : ℕ) : ℝ) / Real.log (b : ℝ))
  let centralPrimes : Finset ℕ := ((Finset.range N).filter Nat.Prime).filter (fun p => N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p)
  let strictFiber : Finset ℕ := (centralPrimes.filter (fun p => (N-p).minFac = s)).filter (fun p => ¬ s ∣ (N-p)/s)
  let strictWeightLayer : ℝ := ∑ p ∈ strictFiber, arithmeticWeight ((N-p)/s)
  let quotientDivisorTerm : ℕ → ℕ → ℝ := fun b d => (ArithmeticFunction.moebius d : ℝ) * h (Real.log (((b / d : ℕ) : ℝ)) / Real.log (b : ℝ))
  let apHitSet : ℕ → Finset ℕ := fun d => centralPrimes.filter (fun q => s*d ∣ N-q)
  let lowerLayerAPHitSet : ℕ → Finset ℕ := fun d => (apHitSet d).filter (fun q => (N-q).minFac < s)
  let sameLayerNonstrictAPHitSet : ℕ → Finset ℕ := fun d => (apHitSet d).filter (fun q => (N-q).minFac = s ∧ q ∉ strictFiber)
  let lowerLeakTotal : ℝ := ∑ d ∈ Finset.range (N+1), ∑ q ∈ lowerLayerAPHitSet d, quotientDivisorTerm ((N-q)/s) d
  let sameLayerLeakTotal : ℝ := ∑ d ∈ Finset.range (N+1), ∑ q ∈ sameLayerNonstrictAPHitSet d, quotientDivisorTerm ((N-q)/s) d
  let centralReciprocalLog : ℕ → ℝ := fun i => 1 / Real.log ((N / 3 + i + 1 : ℕ) : ℝ)
  let quotientLogArgument : ℕ → ℕ → ℝ := fun b d => if 1 < b ∧ d ≤ b then 1 - Real.log (d : ℝ) / Real.log (b : ℝ) else 0
  let centralQuotientIndex : ℕ → ℕ := fun i => (N - (N/3+i+1)) / s
  let centralMovingQuotientCoefficient : ℕ → ℕ → ℝ := fun d i => (ArithmeticFunction.moebius d : ℝ) * h (quotientLogArgument (centralQuotientIndex i) d)
  let bvPrimeWeight : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  let actualIncrement : ℕ → ℕ → ℝ := fun k i => (if k ∣ N - (N/3+i+1) then bvPrimeWeight (N/3+i+1) else 0) - 1/(k.totient:ℝ)
  let centeredCarrierSum : ℕ → ℝ := fun d => ∑ i ∈ Finset.range (((2*N-1)/3-N/3-1)+1), centralReciprocalLog i * centralMovingQuotientCoefficient d i * actualIncrement (s*d) i
  let centeredCarrierBaseline : ℕ → ℝ := fun d => (1 / ((s*d).totient : ℝ)) * ∑ i ∈ Finset.range (((2*N-1)/3-N/3-1)+1), centralReciprocalLog i * centralMovingQuotientCoefficient d i
  (∑ d ∈ Finset.range (N+1), (centeredCarrierSum d + centeredCarrierBaseline d)) = strictWeightLayer + lowerLeakTotal + sameLayerLeakTotal) := by
  intro N s hn hs h wt primes fiber target term hits low same L S reci arg idx coeff w inc A B
  obtain ⟨hs',_,_,hf⟩ := mem_filter.mp hs
  have st : 2 ≤ s := (mem_Icc.mp hs').1
  have sp : 0 < s := by omega
  have sn : 6*s ≤ N := by
    rw [pow_succ] at hf
    exact (Nat.mul_le_mul_right s ((by decide : 6 ≤ 2^4).trans (Nat.pow_le_pow_left st 4))).trans hf
  let R := range (((2*N-1)/3-N/3-1)+1)
  let q (i : ℕ) := N/3+i+1
  have bounds (i : ℕ) (hi : i ∈ R) :
      1 < q i ∧ N < 3*q i ∧ 3*q i < 2*N ∧ 2*s ≤ N-q i := by
    have := mem_range.mp hi
    unfold q
    omega
  have main (d : ℕ) : A d + B d = ∑ x ∈ hits d, term ((N-x)/s) d := by
    unfold A B
    rw [mul_sum,←sum_add_distrib]
    let f := fun i => reci i * coeff d i * inc (s*d) i +
      1 / ((s*d).totient : ℝ) * (reci i * coeff d i)
    let T := R.filter (fun i => (q i).Prime ∧ s*d ∣ N-q i)
    refine Eq.trans (b:=∑ i ∈ T, f i) (sum_subset (filter_subset _ _) ?_).symm ?_
    · intro i hi out
      have no : ¬ ((q i).Prime ∧ s*d ∣ N-q i) := fun a => out (mem_filter.mpr ⟨hi,a⟩)
      have e : (if s*d ∣ N-q i then w (q i) else 0) = 0 := by
        split
        · rename_i v
          exact if_neg (fun a => no ⟨a,v⟩)
        rfl
      change reci i * coeff d i * ((if s*d ∣ N-q i then w (q i) else 0) - _) + _ = 0
      rw [e]
      ring
    refine sum_bij (fun i _ => q i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨a,b,c⟩ := mem_filter.mp hi
      obtain ⟨_,u,v,z⟩ := bounds i a
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩,
        u,v,by omega⟩,c⟩
    · intro i _ j _ e
      unfold q at e
      omega
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨c,u,v,_⟩ := mem_filter.mp a
      have eq : q (x-(N/3+1)) = x := by unfold q; omega
      refine ⟨x-(N/3+1),mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,eq⟩
      rw [eq]
      exact ⟨(mem_filter.mp c).2,b⟩
    · intro i hi
      obtain ⟨a,b,c⟩ := mem_filter.mp hi
      obtain ⟨u,_,_,z⟩ := bounds i a
      have lg := Real.log_pos (by exact_mod_cast u : (1:ℝ) < q i)
      have ds := dvd_trans (dvd_mul_right s d) c
      have dv := (Nat.dvd_div_iff_mul_dvd ds).mpr c
      have hb : 1 < idx i := (Nat.le_div_iff_mul_le sp).mpr z
      have dp := Nat.pos_of_dvd_of_pos dv (show 0 < idx i by omega)
      have dl : d ≤ idx i := Nat.le_of_dvd (by omega) dv
      have gl := Real.log_pos (by exact_mod_cast hb : (1:ℝ) < idx i)
      have eq : coeff d i = term (idx i) d := by
        unfold coeff term arg
        rw [ite_eq_left ⟨hb,dl⟩,Nat.cast_div dv (by positivity : (d:ℝ) ≠ 0),
          Real.log_div (by positivity) (by positivity)]
        rw [sub_div,div_self gl.ne']
      change (1 / Real.log (q i)) * coeff d i *
          ((if s*d ∣ N-q i then w (q i) else 0) - _) +
          _ * (1 / Real.log (q i) * coeff d i) = term (idx i) d
      rw [if_pos c,show w (q i) = Real.log (q i) from if_pos b,eq]
      field_simp
      <;> ring
  have fs (x : ℕ) (hx : x ∈ fiber) : x ∈ primes ∧ (N-x).minFac = s :=
    mem_filter.mp (mem_filter.mp hx).1
  have tt : target = ∑ d ∈ range (N+1),
      ∑ x ∈ (hits d).filter (· ∈ fiber), term ((N-x)/s) d := by
    calc
      _ = ∑ x ∈ fiber, ∑ d ∈ range (N+1), if s*d ∣ N-x then term ((N-x)/s) d else 0 := by
        refine sum_congr rfl ?_
        intro x hx
        obtain ⟨a,b⟩ := fs x hx
        have ds : s ∣ N-x := b ▸ Nat.minFac_dvd (N-x)
        have z := (mem_filter.mp a).2.2.2
        have pos := Nat.div_pos (Nat.le_of_dvd (by omega) ds) sp
        rw [←sum_filter]
        have eq : (range (N+1)).filter (fun d => s*d ∣ N-x) = ((N-x)/s).divisors := by
          ext d
          rw [mem_filter,mem_range,Nat.mem_divisors,Nat.dvd_div_iff_mul_dvd ds]
          exact ⟨fun t => ⟨t.2,pos.ne'⟩, fun t =>
            ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd pos ((Nat.dvd_div_iff_mul_dvd ds).mpr t.1)).trans
              ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))),t.1⟩⟩
        rw [eq]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro d _
        rw [←sum_filter]
        have eq : fiber.filter (fun x => s*d ∣ N-x) = (hits d).filter (· ∈ fiber) := by
          ext x
          simp only [hits,mem_filter]
          exact ⟨fun a => ⟨⟨(fs x a.1).1,a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
        rw [eq]
  rw [tt]
  unfold L S
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro d _
  rw [main]
  unfold low same
  conv_rhs => rw [sum_filter (s:=hits d),sum_filter (s:=hits d),sum_filter (s:=hits d),←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro x hx
  have le := Nat.minFac_le_of_dvd st (dvd_trans (dvd_mul_right s d) (mem_filter.mp hx).2)
  by_cases a : x ∈ fiber
  · simp [a,(fs x a).2]
  rcases lt_or_eq_of_le le with b|b
  · simp [a,b,b.ne]
  · simp [a,b]
