import ScanResidual

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

private theorem ioc_range {G : Type*} [AddCommMonoid G] (f : ℕ→G) (n : ℕ) :
    ∑ k ∈ Ioc 0 n, f k=∑ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le _),sum_range_succ,ih]

private theorem multiple_image {i n : ℕ} (ip : 0 < i) :
    ((Ioc 0 (n/i)).image (i*·))=(Ioc 0 n).filter (i∣·) := by
  ext q
  simp only [mem_image,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨k,⟨p,l⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos ip p,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ip).mp l⟩,dvd_mul_right ..⟩
  · rintro ⟨⟨p,l⟩,k,rfl⟩
    exact ⟨k,⟨Nat.pos_of_mul_pos_left p,(Nat.le_div_iff_mul_le ip).mpr (by simpa [Nat.mul_comm] using l)⟩,rfl⟩

theorem divisor_transpose (D : ℕ→ℤ) (n : ℕ) :
    ∑ q ∈ Ioc 0 n,(D q:ℝ)*Real.log q =
      ∑ i ∈ Ioc 0 n,vonMangoldt i*((∑ k ∈ Ioc 0 (n/i),D (i*k):ℤ):ℝ) := by
  classical
  have row {q : ℕ} (hq : q∈Ioc 0 n) :
      (D q:ℝ)*Real.log q = ∑ i ∈ Ioc 0 n, if i∣q then vonMangoldt i*(D q:ℝ) else 0 := by
    obtain ⟨p,l⟩ := mem_Ioc.mp hq
    have eq : (Ioc 0 n).filter (·∣q)=q.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,p.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 p,
        (Nat.le_of_dvd p h.1).trans l⟩,h.1⟩⟩
    rw [←sum_filter,eq,←sum_mul,vonMangoldt_sum,mul_comm]
  rw [sum_congr rfl (fun q h => row h),sum_comm]
  apply sum_congr rfl
  intro i hi
  have pos := (mem_Ioc.mp hi).1
  rw [←sum_filter,←multiple_image pos,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pos h)]
  push_cast
  rw [mul_sum]

noncomputable def multipleError (i : ℕ) : ℤ :=
  ∑ k ∈ Ioc 0 (R/i),discrepancy (i*k)

theorem discrepancy_from_row {i : ℕ} (ip : 0 < i) (ir : i≤R) (cert : ValidRow i) :
    multipleError i=0 := by
  let v := A/i
  have vp : 0<v := Nat.div_pos (ir.trans (by decide : R≤A)) ip
  have kl : R/i ≤ v.sqrt := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le ip).mpr
    calc R/i*(R/i)*i = (R/i*i)*(R/i) := by ac_rfl
         _ ≤ R*R := Nat.mul_le_mul (Nat.div_mul_le_self R i) (Nat.div_le_self R i)
         _ = A := by decide
  have rt : R=A.sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  have top : v.sqrt≤R := rt ▸ Nat.sqrt_le_sqrt (Nat.div_le_self A i)
  have table : ∑ k ∈ Ioc 0 v.sqrt, tick v i v.sqrt k=1 := by
    rw [ioc_range]
    simpa only [ValidRow,rowSum,v,Nat.add_comm 1] using cert
  have hit (k : ℕ) (hk : k∈Ioc 0 v.sqrt) :
      (mertens (v/k)+μ k*(↑(v/k-v.sqrt):ℤ))-tick v i v.sqrt k =
        if k≤R/i then discrepancy (i*k) else 0 := by
    obtain ⟨kp,ks⟩ := mem_Ioc.mp hk
    have nested : v/k=A/(i*k) := Nat.div_div_eq_div_mul A i k
    unfold tick lookupM
    rw [muValue_correct k kp (ks.trans top),Int.ofNat_eq_natCast]
    by_cases low : k≤R/i
    · have prod : i*k≤R := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ip).mp low
      rw [ite_eq_left prod,ite_eq_left low,discrepancy,nested]; abel
    · have prod : ¬i*k≤R := fun p => low ((Nat.le_div_iff_mul_le ip).mpr (by simpa [Nat.mul_comm] using p))
      have b : v/k≤R := by
        rw [nested]
        exact (Nat.div_le_div_left (by omega : R ≤ i*k) (by decide : 0<R)).trans (by decide)
      rw [ite_eq_right prod,ite_eq_right low,smallValue_correct b,sub_self]
  have eq := sum_congr rfl hit
  rw [sum_sub_distrib,mertens_diagonal vp,table,sub_self,←sum_filter] at eq
  have cut : (Ioc 0 v.sqrt).filter (·≤R/i)=Ioc 0 (R/i) := by
    ext k; simp only [mem_filter,mem_Ioc]; omega
  rw [cut] at eq
  exact eq.symm

theorem sparse_error : openError =
    ∑ i ∈ Ioc 0 R, vonMangoldt i*(multipleError i:ℝ) := by
  rw [←show (∑ q ∈ Ioc 0 R,(discrepancy q:ℝ)*Real.log q)=
      ∑ i ∈ Ioc 0 R,vonMangoldt i*(multipleError i:ℝ) from divisor_transpose discrepancy R,
    ioc_range]
  let f := fun j : ℕ => (discrepancy (j+1):ℝ)*Real.log (j+1:ℕ)
  change (∑ j ∈ range 707106,f j)=∑ j ∈ range (707106+292894),f j
  rw [sum_range_add]
  have h : (∑ j ∈ range 292894, f (707106+j))=0 := by
    apply sum_eq_zero
    intro j hj
    have lim := mem_range.mp hj
    have eq := tail_values (q:=707106+j+1) (by omega) (by dsimp [R]; omega)
    have zero : discrepancy (707106+j+1)=0 := sub_eq_zero.mpr eq.symm
    simp only [f,zero,Int.cast_zero,zero_mul]
  rw [h,add_zero]

theorem anchor_from_prime_powers {c : ℕ}
    (upper : ∀ q, c≤q → q≤R → TrueAt q)
    (certs : ∀ i, 0 < i → i<c → i≤R → IsPrimePow i → multipleError i=0) :
    |Chebyshev.psi (A:ℝ)-(A:ℝ)| ≤ 500000 := by
  have zero : openError=0 := by
    rw [sparse_error]
    apply sum_eq_zero
    intro i hi
    obtain ⟨ip,ir⟩ := mem_Ioc.mp hi
    by_cases pow : IsPrimePow i
    · have e : multipleError i=0 := by
        by_cases l : i<c
        · exact certs i ip l ir pow
        · apply sum_eq_zero
          intro k hk
          obtain ⟨kp,kr⟩ := mem_Ioc.mp hk
          have r : i*k≤R := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ip).mp kr
          have left : i ≤ i*k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left i kp
          exact sub_eq_zero.mpr (upper _ (by omega) r).symm
      rw [e,Int.cast_zero,mul_zero]
    · rw [vonMangoldt_eq_zero_iff.mpr pow,zero_mul]
  exact anchor_of_residual (by rw [zero]; norm_num) (by rw [zero]; norm_num)

end ButheAnchor.Seven
