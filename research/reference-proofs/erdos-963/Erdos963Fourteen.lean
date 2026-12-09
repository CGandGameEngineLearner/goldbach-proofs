import Erdos963OrderedAffine

/-!
# Affine dissociation in fourteen integers

Any fourteen integers contain a six-element subset whose equal-cardinality subset sums
are distinct. The argument first treats mixed parity using the seven-point extremizers,
then handles pure parity by an affine dilation and induction on interval width.
See the note affine_fourteen in plasma-ai/erdos at commit
5c555a89c6305fa110d3280c5e3561bfaff946da.
-/

namespace Erdos963.OrderedAffine

def SmallSign (z : ℤ) : Prop := z = -1 ∨ z = 0 ∨ z = 1

/-- Integer affine dissociation in terms of balanced signed relations. -/
def NoBalancedRelation {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, SmallSign (c i)) → (∑ i, c i)=0 →
    (∑ i, c i*v i)=0 → ∀ i, c i=0

private theorem sign_decomposition {n : ℕ} (c v : Fin n → ℤ) (hc : ∀ i, SmallSign (c i)) :
    (∑ i, c i * v i) =
      (∑ i ∈ Finset.univ.filter (fun i => c i = 1), v i) -
      ∑ i ∈ Finset.univ.filter (fun i => c i = -1), v i := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases hc i with h|h|h <;> simp [h]

theorem integer_affine_iff_no_balanced {n : ℕ} (v : Fin n → ℤ) :
    IntegerAffinelyDissociated v ↔ NoBalancedRelation v := by
  constructor
  · intro hv c hc hb hw
    let p := Finset.univ.filter (fun i => c i=1)
    let m := Finset.univ.filter (fun i => c i= -1)
    have hcounts := sign_decomposition c (fun _ => 1) hc
    have eqcounts : (p.card : ℤ) = m.card := by
      simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at hcounts
      dsimp [p,m]
      omega
    have eqw := sign_decomposition c v hc
    have eqval : (∑ i ∈ p, v i) = ∑ i ∈ m, v i := by
      change (∑ i, c i*v i) = (∑ i ∈ p, v i) - (∑ i ∈ m, v i) at eqw
      omega
    have equal : p=m := hv _ _ (by exact_mod_cast eqcounts) eqval
    intro i
    rcases hc i with h|h|h
    · have hmem : i ∈ m := by simp [m,h]
      rw [← equal] at hmem
      exfalso
      simp [p,h] at hmem
    · exact h
    · have hmem : i ∈ p := by simp [p,h]
      rw [equal] at hmem
      exfalso
      simp [m,h] at hmem
  · intro h A B hcard hs
    let c (i : Fin n) : ℤ := (if i∈A then 1 else 0)-(if i∈B then 1 else 0)
    have hc (i : Fin n) : SmallSign (c i) := by
      by_cases ha : i∈A <;> by_cases hb : i∈B <;> simp [c,SmallSign,ha,hb]
    have weighted (D : Finset (Fin n)) (w : Fin n → ℤ) :
        (∑ i : Fin n, if i∈D then w i else 0) = ∑ i ∈ D, w i := by
      rw [← Finset.sum_filter]
      simp
    have hwt : (∑ i, c i*v i)=0 := by
      simp only [c, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, weighted,
        hs, sub_self]
    have hbt : (∑ i, c i)=0 := by
      simp only [c,Finset.sum_sub_distrib,weighted _ (fun _ => (1:ℤ)),Finset.sum_const,
        nsmul_eq_mul,mul_one,hcard,sub_self]
    have hall := h c hc hbt hwt
    ext i
    have hi := hall i
    by_cases ha : i∈A <;> by_cases hb : i∈B <;> simp [c,ha,hb] at hi ⊢

/-- A nonzero affine rescaling of an integer tuple preserves all equal-size
subset-sum collisions. -/
theorem affine_rescale {n : ℕ} {v : Fin n → ℤ} (h : IntegerAffinelyDissociated v)
    (a k : ℤ) (hk : k ≠ 0) : IntegerAffinelyDissociated (fun i => a+k*v i) := by
  rw [integer_affine_iff_no_balanced] at h ⊢
  intro c hc hb hw
  apply h c hc hb
  have step : (∑ i, c i*(a+k*v i)) = a*(∑ i,c i)+k*(∑ i,c i*v i) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [step,hb,mul_zero,zero_add] at hw
  exact (mul_eq_zero.mp hw).resolve_left hk

end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

def appendPoint {n : ℕ} (v : Fin n → ℤ) (z : ℤ) : Fin (n+1) → ℤ :=
  Fin.lastCases z v

/-- Appending one member of the opposite parity preserves affine
dissociation when all existing members have the same parity. -/
theorem append_opposite_parity {n : ℕ} {v : Fin n → ℤ} (hv : IntegerAffinelyDissociated v)
    (a z : ℤ) (hpar : ∀ i, (v i-a)%2=0) (hoz : (z-a)%2=1) :
    IntegerAffinelyDissociated (appendPoint v z) := by
  apply (integer_affine_iff_no_balanced _).mpr
  intro c hc hb hw
  let cs (i : Fin n) := c i.castSucc
  let d := c (Fin.last n)
  have hb' : (∑ i, cs i)+d=0 := by
    simpa only [Fin.sum_univ_castSucc,cs,d] using hb
  have hw' : (∑ i, cs i*v i)+d*z=0 := by
    simpa [Fin.sum_univ_castSucc,cs,d,appendPoint] using hw
  have evenSum : 2 ∣ ∑ i, cs i*(v i-a) := by
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (Int.dvd_iff_emod_eq_zero.mpr (hpar i)) _
  have rearrange : (∑ i, cs i*(v i-a)) = (∑ i, cs i*v i)-a*(∑ i, cs i) := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have rel : (∑ i, cs i*(v i-a))+d*(z-a)=0 := by
    rw [rearrange]
    linear_combination hw'-a*hb'
  obtain ⟨k,hk⟩ := evenSum
  have hd : d=0 := by
    have hs : SmallSign d := hc _
    rcases hs with h|h|h
    · rw [h] at rel
      omega
    · exact h
    · rw [h] at rel
      omega
  rw [hd,add_zero] at hb'
  rw [hd,zero_mul,add_zero] at hw'
  have cc := (integer_affine_iff_no_balanced _).mp hv cs (fun i => hc _) hb' hw'
  intro i
  exact Fin.lastCases hd cc i


end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

def splitSix (x y z p q t g : ℤ) : Fin 6 → ℤ :=
  ![2*x,2*y,2*z,g+2*p,g+2*q,g+2*t]

set_option maxHeartbeats 3000000 in
private theorem signs_of_compatible (x y z p q t g : ℤ)
    (hxy : x < y) (hyz : y < z) (hpq : p < q) (hqt : q < t) (ho : g%2=1)
    (hc : ¬ CrossClash x y z p q t g) (i j k l m n : ℤ)
    (hi : SmallSign i) (hj : SmallSign j) (hk : SmallSign k)
    (hl : SmallSign l) (hm : SmallSign m) (hn : SmallSign n)
    (hb : i+j+k+l+m+n=0)
    (hv : i*(2*x)+j*(2*y)+k*(2*z)+l*(g+2*p)+m*(g+2*q)+n*(g+2*t)=0) :
    i=0 ∧ j=0 ∧ k=0 ∧ l=0 ∧ m=0 ∧ n=0 := by
  rcases hi with rfl|rfl|rfl
  · rcases hj with rfl|rfl|rfl
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
          · exfalso; rcases hn with h|h|h <;> omega
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inl (by omega))))
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inl (by omega))
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inl (by omega)))
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
  · rcases hj with rfl|rfl|rfl
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
          · exfalso; rcases hn with h|h|h <;> omega
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            norm_num
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))))))))))
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
  · rcases hj with rfl|rfl|rfl
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inl (by omega)))
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inl (by omega))
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inl (by omega))))
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
    · rcases hk with rfl|rfl|rfl
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 1 := by omega
            subst n
            exfalso
            omega
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            omega
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = 0 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            exact hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
      · rcases hl with rfl|rfl|rfl
        · rcases hm with rfl|rfl|rfl
          · have en : n = -1 := by omega
            subst n
            exfalso
            omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
        · rcases hm with rfl|rfl|rfl
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega
          · exfalso; rcases hn with h|h|h <;> omega

theorem compatible_six_affine (x y z p q t g : ℤ)
    (hxy : x < y) (hyz : y < z) (hpq : p < q) (hqt : q < t)
    (ho : g%2=1) (hc : ¬ CrossClash x y z p q t g) :
    IntegerAffinelyDissociated (splitSix x y z p q t g) := by
  apply (integer_affine_iff_no_balanced _).mpr
  intro c hsign hbal hweighted
  have hb : c 0+c 1+c 2+c 3+c 4+c 5=0 := by
    simpa [Fin.sum_univ_succ,← add_assoc] using hbal
  have hv : c 0*(2*x)+c 1*(2*y)+c 2*(2*z)+c 3*(g+2*p)+c 4*(g+2*q)+c 5*(g+2*t)=0 := by
    simpa [splitSix,Fin.sum_univ_succ,← add_assoc] using hweighted
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := signs_of_compatible x y z p q t g hxy hyz hpq hqt ho hc
    _ _ _ _ _ _ (hsign 0) (hsign 1) (hsign 2) (hsign 3) (hsign 4) (hsign 5) hb hv
  intro i
  fin_cases i <;> assumption

theorem strictMono_hexagonalRadii {r d : ℤ} (hr : 0 < r) (hd : 0 < d) :
    StrictMono (hexagonalRadii r d) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> dsimp [hexagonalRadii] <;> omega

theorem opposite_hexagons_six (r d u e g : ℤ) (hr : 0 < r) (hd : 0 < d)
    (hu : 0 < u) (he : 0 < e) (hg : 0 < g) (ho : g%2=1) :
    ∃ i j k l m n : Fin 7, i < j ∧ j < k ∧ l < m ∧ m < n ∧
      IntegerAffinelyDissociated
        (splitSix (hexagonalRadii r d i) (hexagonalRadii r d j) (hexagonalRadii r d k)
          (hexagonalRadii u e l) (hexagonalRadii u e m) (hexagonalRadii u e n) g) := by
  obtain ⟨i,j,k,l,m,n,hij,hjk,hlm,hmn,hc⟩ := opposite_hexagons_compatible r d u e g hr hd hu he hg ho
  exact ⟨i,j,k,l,m,n,hij,hjk,hlm,hmn,compatible_six_affine _ _ _ _ _ _ _
    (strictMono_hexagonalRadii hr hd hij) (strictMono_hexagonalRadii hr hd hjk)
    (strictMono_hexagonalRadii hu he hlm) (strictMono_hexagonalRadii hu he hmn) ho hc⟩


end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

def HasAffineTuple (n : ℕ) (S : Finset ℤ) : Prop :=
  ∃ v : Fin n → ℤ, (∀ i, v i ∈ S) ∧ IntegerAffinelyDissociated v

private theorem half_radii_of_seven {A : Finset ℤ} (ha : A.card=7) {res : ℤ}
    (hpar : ∀ a∈A, a%2=res)
    (hn : ∀ v : Fin 5 → ℤ, StrictMono v → (∀ i, v i∈A) → ¬ IntegerAffinelyDissociated v) :
    ∃ t r d : ℤ, 0<r ∧ 0<d ∧ t%2=res ∧ ∀ i, t+2*hexagonalRadii r d i∈A := by
  obtain ⟨t,u,v,hu,huv,heq⟩ := seven_integers_hexagon A ha hn
  have ht := hpar t (by rw [heq]; simp)
  have htu := hpar (t+u) (by rw [heq]; simp)
  have htv := hpar (t+v) (by rw [heq]; simp)
  refine ⟨t,u/2,v/2-u/2,by omega,by omega,ht,?_⟩
  intro i
  rw [heq]
  fin_cases i <;> simp [hexagonalRadii] <;> omega

private theorem join_hexagons {S : Finset ℤ} {a b r d u e : ℤ} (hab : a<b)
    (hodd : (b-a)%2=1) (hr : 0<r) (hd : 0<d) (hu : 0<u) (he : 0<e)
    (ha : ∀ i, a+2*hexagonalRadii r d i∈S) (hb : ∀ i, b+2*hexagonalRadii u e i∈S) :
    HasAffineTuple 6 S := by
  obtain ⟨i,j,k,l,m,n,_,_,_,_,hf⟩ := opposite_hexagons_six r d u e (b-a)
    hr hd hu he (sub_pos.mpr hab) hodd
  let v := splitSix (hexagonalRadii r d i) (hexagonalRadii r d j) (hexagonalRadii r d k)
    (hexagonalRadii u e l) (hexagonalRadii u e m) (hexagonalRadii u e n) (b-a)
  have hnew := affine_rescale hf a 1 (by decide)
  refine ⟨(fun t => a+v t),?_,by simpa only [one_mul,v] using hnew⟩
  intro t
  fin_cases t
  · exact ha i
  · exact ha j
  · exact ha k
  · convert hb l using 1
    dsimp [v,splitSix]
    ring
  · convert hb m using 1
    dsimp [v,splitSix]
    ring
  · convert hb n using 1
    dsimp [v,splitSix]
    ring

private theorem no_five_of_opposite {S A : Finset ℤ} (hn : ¬HasAffineTuple 6 S)
    (hsub : A⊆S) (a z : ℤ) (hz : z∈S) (hpar : ∀ y∈A, (y-a)%2=0)
    (hop : (z-a)%2=1) (v : Fin 5 → ℤ) (_ : StrictMono v) (hvm : ∀ i, v i∈A) :
    ¬IntegerAffinelyDissociated v := by
  intro hv
  apply hn
  refine ⟨appendPoint v z,?_,append_opposite_parity hv a z (fun i => hpar _ (hvm i)) hop⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.lastCases z v (Fin.last 5)∈S
    rw [Fin.lastCases_last]
    exact hz
  · simpa [appendPoint] using hsub (hvm j)

private theorem seven_upper {A : Finset ℤ}
    (hno : ∀ v : Fin 5 → ℤ, StrictMono v → (∀ i, v i∈A) → ¬IntegerAffinelyDissociated v) :
    A.card≤7 := by
  by_contra! h
  obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq (show 8≤A.card by omega)
  obtain ⟨v,hv,hm,hd⟩ := eight_integers_extract_five B hcard
  exact hno v hv (fun i => hB (hm i)) hd

/-- Fourteen integers of both parities contain an affinely dissociated six-tuple. -/
theorem fourteen_mixed (S : Finset ℤ) (hS : S.card=14)
    (heven : ∃ x ∈ S, x%2=0) (hodd : ∃ x ∈ S, x%2=1) : HasAffineTuple 6 S := by
  let A := S.filter (fun x => x%2=0)
  let B := S.filter (fun x => x%2=1)
  obtain ⟨z0,hz0,h0⟩ := heven
  obtain ⟨z1,hz1,h1⟩ := hodd
  have subA : A⊆S := Finset.filter_subset _ _
  have subB : B⊆S := Finset.filter_subset _ _
  have parA (y : ℤ) (hy : y∈A) : y%2=0 := (Finset.mem_filter.mp hy).2
  have parB (y : ℤ) (hy : y∈B) : y%2=1 := (Finset.mem_filter.mp hy).2
  have hp : A∪B=S := by
    ext y
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hm,_⟩|⟨hm,_⟩) <;> exact hm
    · intro hm
      have both : y%2=0 ∨ y%2=1 := by omega
      exact both.elim (fun z => Or.inl ⟨hm,z⟩) (fun z => Or.inr ⟨hm,z⟩)
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have h0' := parA y hy
    have h1' := parB y hz
    omega
  have size : A.card+B.card=14 := by
    rw [← Finset.card_union_of_disjoint disj,hp,hS]
  by_contra hn
  have noA := no_five_of_opposite hn subA 0 z1 hz1
    (fun y hy => by simpa only [sub_zero] using parA y hy) (by simpa using h1)
  have noB := no_five_of_opposite hn subB 1 z0 hz0
    (fun y hy => by have h := parB y hy; omega) (by omega)
  have lenA := seven_upper noA
  have lenB := seven_upper noB
  obtain ⟨a,r,d,hr,hd,ha,hmA⟩ := half_radii_of_seven (by omega : A.card=7) parA noA
  obtain ⟨b,u,e,hu,he,hb,hmB⟩ := half_radii_of_seven (by omega : B.card=7) parB noB
  apply hn
  by_cases h : a<b
  · exact join_hexagons h (by omega) hr hd hu he (fun i => subA (hmA i)) (fun i => subB (hmB i))
  · exact join_hexagons (by omega : b<a) (by omega) hu he hr hd
      (fun i => subB (hmB i)) (fun i => subA (hmA i))


end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

private theorem bounded_fourteen (width : ℕ) :
    ∀ (S : Finset ℤ) (a : ℤ), a∈S → S.card=14 →
      (∀ x∈S, a≤x ∧ x≤a+width) → HasAffineTuple 6 S := by
  induction width using Nat.strong_induction_on with
  | ind width ih =>
    intro S a ha hcard hbound
    by_cases hm : (∃ x∈S, x%2=0) ∧ (∃ x∈S, x%2=1)
    · exact fourteen_mixed S hcard hm.1 hm.2
    have parity (x : ℤ) (hx : x∈S) : (x-a)%2=0 := by
      by_contra hn
      have alternatives : (x%2=0 ∧ a%2=1) ∨ (a%2=0 ∧ x%2=1) := by omega
      rcases alternatives with ⟨h0,h1⟩|⟨h0,h1⟩
      · exact hm ⟨⟨x,hx,h0⟩,a,ha,h1⟩
      · exact hm ⟨⟨a,ha,h0⟩,x,hx,h1⟩
    have pos : 0<width := by
      by_contra! hn
      have hs : S⊆{a} := by
        intro x hx
        have h := hbound x hx
        simp only [Finset.mem_singleton]
        omega
      have bound := Finset.card_le_card hs
      simp only [Finset.card_singleton] at bound
      omega
    let half (x : ℤ) := (x-a)/2
    have recover (x : ℤ) (hx : x∈S) : a+2*half x=x := by
      have hh := parity x hx
      dsimp [half]
      omega
    have hi : Set.InjOn half (↑S : Set ℤ) := by
      intro x hx y hy eq
      have hr := recover x hx
      have ht := recover y hy
      omega
    let T := S.image half
    have hcardT : T.card=14 := (Finset.card_image_of_injOn hi).trans hcard
    have hzero : (0:ℤ) ∈ T := Finset.mem_image.mpr ⟨a,ha,by simp [half]⟩
    have bounds (t : ℤ) (ht : t∈T) : 0≤t ∧ t≤0+(width/2:ℕ) := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      have hh := hbound x hx
      dsimp [half]
      omega
    obtain ⟨v,hv,hd⟩ := ih (width/2) (by omega) T 0 hzero hcardT bounds
    refine ⟨fun i => a+2*v i,?_,affine_rescale hd a 2 (by decide)⟩
    intro i
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp (hv i)
    change a+2*v i∈S
    rw [← heq,recover x hx]
    exact hx

/-- Every fourteen-element set of integers contains an affinely dissociated six-tuple. -/
theorem fourteen_integers_extract_six (S : Finset ℤ) (hS : S.card=14) : HasAffineTuple 6 S := by
  have hnon : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hnon
  let b := S.max' hnon
  apply bounded_fourteen (b-a).toNat S a (S.min'_mem hnon) hS
  intro x hx
  have hl : a≤x := S.min'_le x hx
  have hu : x≤b := S.le_max' x hx
  exact ⟨hl,by omega⟩


end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

/-- Affine dissociation of an actual integer set. -/
def IntegerAffineSet (D : Finset ℤ) : Prop :=
  ∀ A ⊆ D, ∀ B ⊆ D, A.card=B.card → (∑ a ∈ A, a)=(∑ b ∈ B, b) → A=B

theorem actual_set_of_tuple {n : ℕ} {S : Finset ℤ} (h : HasAffineTuple n S) :
    ∃ D ⊆ S, D.card = n ∧ IntegerAffineSet D := by
  obtain ⟨v,hm,hv⟩ := h
  have inj : Function.Injective v := by
    intro i j hh
    have h := hv {i} {j} (by simp) (by simpa using hh)
    simpa using h
  let e : Fin n ↪ ℤ := ⟨v,inj⟩
  refine ⟨Finset.univ.map e,?_,by simp,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact hm i
  · intro A hA B hB hlen hsum
    obtain ⟨A',_,rfl⟩ := Finset.subset_map_iff.mp hA
    obtain ⟨B',_,rfl⟩ := Finset.subset_map_iff.mp hB
    apply congrArg (Finset.map e)
    apply hv A' B' (by simpa using hlen)
    simpa [e] using hsum

/-- Fourteen integers always contain an affinely dissociated six-element subset. -/
theorem fourteen_integers_affine_six_set (S : Finset ℤ) (hS : S.card=14) :
    ∃ D ⊆ S, D.card=6 ∧ IntegerAffineSet D :=
  actual_set_of_tuple (fourteen_integers_extract_six S hS)

/-- Eight integers always contain an affinely dissociated five-element subset. -/
theorem eight_integers_affine_five_set (S : Finset ℤ) (hS : S.card=8) :
    ∃ D ⊆ S, D.card=5 ∧ IntegerAffineSet D := by
  obtain ⟨v,_,hm,hv⟩ := eight_integers_extract_five S hS
  exact actual_set_of_tuple ⟨v,hm,hv⟩


end Erdos963.OrderedAffine

#print axioms Erdos963.OrderedAffine.fourteen_integers_affine_six_set
#print axioms Erdos963.OrderedAffine.eight_integers_affine_five_set
