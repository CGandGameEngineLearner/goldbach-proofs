import QuotientSplit

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

theorem mertens_tail (v s : ℕ) (sq : v<(s+1)*(s+1)) :
    (∑ d ∈ Ioc s v, mertens (v/d)) =
    ∑ k ∈ Ioc 0 s, μ k*(↑(v/k-s):ℤ) := by
  have inner (d : ℕ) (hd : d∈Ioc s v) :
      mertens (v/d) = ∑ k ∈ Ioc 0 s, (if k*d≤v then μ k else 0) := by
    have h := (mem_Ioc.mp hd).1
    have dp : 0<d := Nat.zero_lt_of_lt h
    have cutoff : v/d ≤ s := by
      by_contra! hh
      exact sq.not_ge ((Nat.mul_le_mul (by omega : s+1≤v/d) (by omega : s+1≤d)).trans
        (Nat.div_mul_le_self v d))
    rw [←sum_filter]
    unfold mertens
    apply sum_congr _ (by intros; rfl)
    ext k
    simp only [mem_Ioc,mem_filter,Nat.le_div_iff_mul_le dp]
    constructor
    · rintro ⟨p,q⟩; exact ⟨⟨p, ((Nat.le_div_iff_mul_le dp).mpr q).trans cutoff⟩,q⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl inner,sum_comm]
  apply sum_congr rfl
  intro k hk
  have kp := (mem_Ioc.mp hk).1
  rw [←sum_filter]
  have key : ((Ioc s v).filter fun d => k*d≤v) = Ioc s (v/k) := by
    ext d
    simp only [mem_Ioc,mem_filter]
    constructor
    · rintro ⟨⟨l,_⟩,r⟩
      exact ⟨l,(Nat.le_div_iff_mul_le kp).mpr (by simpa [Nat.mul_comm] using r)⟩
    · rintro ⟨l,r⟩
      exact ⟨⟨l,r.trans (Nat.div_le_self ..)⟩,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le kp).mp r⟩
  rw [key,sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_comm]

theorem mertens_diagonal {v : ℕ} (hv : 0<v) :
    ∑ k ∈ Ioc 0 v.sqrt, (mertens (v/k)+μ k*(↑(v/k-v.sqrt):ℤ))=1 := by
  rw [sum_add_distrib,←mertens_tail v v.sqrt (Nat.lt_succ_sqrt v),
    sum_Ioc_consecutive (fun k => mertens (v/k)) (Nat.zero_le _) (Nat.sqrt_le_self _)]
  exact mertens_convolution hv

/-- A supplied diagonal is triangular: only its k=1 entry has the current argument. -/
theorem diagonal_sound {v : ℕ} (hv : 0<v) (m u : ℕ→ℤ)
    (hm : ∀ k, 1<k → k≤v.sqrt → m k=mertens (v/k))
    (hu : ∀ k, 0<k → k≤v.sqrt → u k=μ k)
    (hc : (∑ k ∈ Ioc 0 v.sqrt, (m k+u k*(↑(v/k-v.sqrt):ℤ)))=1) :
    m 1=mertens v := by
  have sqpos : 1 ≤ v.sqrt := Nat.le_sqrt.mpr (by simpa using (show 1 ≤ v by omega))
  have truth := mertens_diagonal hv
  have eq : (∑ k ∈ Ioc 1 v.sqrt, (m k+u k*(↑(v/k-v.sqrt):ℤ))) =
      ∑ k ∈ Ioc 1 v.sqrt, (mertens (v/k)+μ k*(↑(v/k-v.sqrt):ℤ)) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨l,r⟩ := mem_Ioc.mp hk
    rw [hm k l r,hu k (by omega) r]
  rw [←sum_Ioc_consecutive _ (by decide : 0≤1) sqpos,eq] at hc
  rw [←sum_Ioc_consecutive _ (by decide : 0≤1) sqpos] at truth
  simp [hu 1 (by decide) sqpos] at truth hc
  linarith

end ButheAnchor.Seven
