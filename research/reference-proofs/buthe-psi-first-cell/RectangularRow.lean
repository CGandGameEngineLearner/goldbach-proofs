import PrimePowerResidual

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

theorem rectangular_tail (v K D : ℕ) (cut : v<(D+1)*(K+1)) :
    (∑ j ∈ Ioc K v, mertens (v/j)) =
    ∑ d ∈ Ioc 0 D, μ d*(↑(v/d-K):ℤ) := by
  have inner (j : ℕ) (hj : j∈Ioc K v) :
      mertens (v/j) = ∑ d ∈ Ioc 0 D, if d*j≤v then μ d else 0 := by
    have l := (mem_Ioc.mp hj).1
    have jp : 0<j := by omega
    have upper : v/j≤D := by
      by_contra! h
      exact cut.not_ge ((Nat.mul_le_mul (by omega : D+1≤v/j) (by omega : K+1≤j)).trans
        (Nat.div_mul_le_self v j))
    rw [←sum_filter]
    unfold mertens
    apply sum_congr _ (by intros; rfl)
    ext d
    simp only [mem_Ioc,mem_filter,Nat.le_div_iff_mul_le jp]
    exact ⟨fun h => ⟨⟨h.1,((Nat.le_div_iff_mul_le jp).mpr h.2).trans upper⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [sum_congr rfl inner,sum_comm]
  apply sum_congr rfl
  intro d hd
  have dp := (mem_Ioc.mp hd).1
  rw [←sum_filter]
  have key : ((Ioc K v).filter fun j => d*j≤v)=Ioc K (v/d) := by
    ext j
    simp only [mem_Ioc,mem_filter]
    exact ⟨fun h => ⟨h.1.1,(Nat.le_div_iff_mul_le dp).mpr (by simpa [Nat.mul_comm] using h.2)⟩,
      fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self ..)⟩,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le dp).mp h.2⟩⟩
  rw [key,sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_comm]

theorem rectangular_truth {v K D : ℕ} (vp : 0<v) (kv : K≤v)
    (area : K*D≤v) (cut : v<(D+1)*(K+1)) :
    (∑ k ∈ Ioc 0 K,mertens (v/k)) + (∑ d ∈ Ioc 0 D,μ d*(v/d:ℕ)) -
      mertens D*(K:ℤ)=1 := by
  have h := mertens_convolution vp
  rw [←sum_Ioc_consecutive (fun k => mertens (v/k)) (Nat.zero_le K) kv,
    rectangular_tail v K D cut] at h
  have term (d : ℕ) (hd : d∈Ioc 0 D) : μ d*(↑(v/d-K):ℤ)=μ d*(v/d:ℕ)-μ d*(K:ℤ) := by
    obtain ⟨p,l⟩ := mem_Ioc.mp hd
    have b : K≤v/d := (Nat.le_div_iff_mul_le p).mpr ((Nat.mul_le_mul_left K l).trans area)
    rw [Int.ofNat_sub b,mul_sub]
  rw [sum_congr rfl term,sum_sub_distrib,←sum_mul] at h
  rw [show (∑ d ∈ Ioc 0 D,μ d)=mertens D from rfl] at h
  simpa only [←add_sub_assoc] using h

theorem rectangular_error {i K D : ℕ} (ip : 0 < i) (ir : i≤R)
    (kv : K≤A/i) (within : R/i≤K) (area : K*D≤A/i) (cut : A/i<(D+1)*(K+1))
    (dcap : D≤R)
    (checked : (∑ k ∈ Ioc 0 K, lookupM (A/i) i k) +
      (∑ d ∈ Ioc 0 D,muValue d*((A/d)/i:ℕ)) - smallValue D*(K:ℤ)=1) :
    multipleError i=0 := by
  let v := A/i
  have vp : 0<v := Nat.div_pos (ir.trans (by decide : R≤A)) ip
  have truth := rectangular_truth vp kv area cut
  have same (d : ℕ) (hd : d∈Ioc 0 D) : muValue d*((A/d)/i:ℕ)=μ d*(v/d:ℕ) := by
    obtain ⟨l,h⟩ := mem_Ioc.mp hd
    rw [muValue_correct d l (h.trans dcap)]
    simp only [v,Nat.div_div_eq_div_mul,Nat.mul_comm d i]
  rw [sum_congr rfl same,smallValue_correct dcap] at checked
  have sums : ∑ k ∈ Ioc 0 K, mertens (v/k) - ∑ k ∈ Ioc 0 K, lookupM v i k=0 := by
    change (∑ k ∈ Ioc 0 K, lookupM v i k) + _ - _ = 1 at checked
    omega
  rw [←sum_sub_distrib] at sums
  have term (k : ℕ) (_ : k∈Ioc 0 K) :
      mertens (v/k)-lookupM v i k=if k≤R/i then discrepancy (i*k) else 0 := by
    have nested : v/k=A/(i*k) := Nat.div_div_eq_div_mul A i k
    unfold lookupM
    by_cases low : k≤R/i
    · have prod : i*k≤R := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ip).mp low
      rw [ite_eq_left prod,ite_eq_left low,discrepancy,nested]
    · have prod : ¬i*k≤R := fun p => low ((Nat.le_div_iff_mul_le ip).mpr (by simpa [Nat.mul_comm] using p))
      have cap : v/k≤R := by
        rw [nested]
        exact (Nat.div_le_div_left (by omega : R ≤ i*k) (by decide : 0<R)).trans (by decide)
      rw [ite_eq_right prod,ite_eq_right low,smallValue_correct cap,sub_self]
  rw [sum_congr rfl term,←sum_filter] at sums
  have eq : (Ioc 0 K).filter (·≤R/i)=Ioc 0 (R/i) := by
    ext k; simp only [mem_filter,mem_Ioc]; omega
  rw [eq] at sums
  exact sums

end ButheAnchor.Seven
