import Conjectures.Collatz.InverseSublinearBias.Pieces
import Conjectures.Collatz.InverseSublinearBias.Packet

noncomputable section
open Finset
namespace SubBias

open scoped ComplexConjugate
variable {x : ℝ} {k h A H : ℕ}

lemma ep_residue {M : ℕ} (hx : ep (x*M) = 1) (n : ℕ) :
    ep (x*n) = ep (x*↑(n % M)) := by
  have t := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div n M)
  push_cast at t
  conv_lhs => rw [← t,mul_add,← mul_assoc x (M:ℝ),ep_add,ep_mul_nat (x*M),hx,one_pow,mul_one]

lemma units_cancel (k : ℕ) (hx : ep (x*3^(k+1)) = 1) (hy : ep (x*3) ≠ 1) :
    ∑ i ∈ MX.units k, ep (x*i) = 0 := by
  have he : ep x ≠ 1 := by
    intro t
    apply hy
    simpa only [Nat.cast_ofNat,t,one_pow] using ep_mul_nat x 3
  have hn : ep (x*↑(3^(k+1):ℕ)) = 1 := by push_cast; exact hx
  have u := sum_filter_add_sum_filter_not (range (3^(k+1))) (fun z => z % 3 = 0)
    (fun i : ℕ => ep (x*i))
  rw [ep_cancel hn he] at u
  have t : (∑ i ∈ range (3^(k+1)) with i % 3 = 0, ep (x*i)) = 0 := by
    have v : ep (x*3*↑(3^k:ℕ)) = 1 := by push_cast; rw [← hx,pow_succ']; ring_nf
    refine Eq.trans ?_ (ep_cancel v hy)
    refine sum_nbij (fun i => i/3) ?_ ?_ ?_ ?_
    · intro i hi
      have h := mem_range.mp (mem_filter.mp hi).1
      rw [pow_succ] at h
      exact mem_range.mpr (by omega)
    · intro i hi j hj
      change i/3 = j/3 → i = j
      have ui := (mem_filter.mp hi).2
      have uj := (mem_filter.mp hj).2
      omega
    · intro i hi
      have h := mem_range.mp hi
      refine ⟨3*i,mem_filter.mpr ⟨mem_range.mpr ?_,by omega⟩,by change 3*i/3 = i; omega⟩
      rw [pow_succ']
      omega
    · intro i hi
      have h : (i:ℝ) = 3*↑(i/3:ℕ) := by
        exact_mod_cast (show i = 3*(i/3) by have := (mem_filter.mp hi).2; omega)
      rw [mul_assoc x,h]
  rw [t,zero_add] at u
  exact u

lemma cycle_cancel (k : ℕ) (hx : ep (x*3^(k+1)) = 1) (hy : ep (x*3) ≠ 1) :
    ∑ i ∈ range (2*3^k), ep (x*2^i) = 0 := by
  have h1 : 1 ∈ MX.units k := by
    have hb : 1 < 3^(k+1) := one_lt_pow₀ (by decide : 1 < (3:ℕ)) (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr hb,by decide⟩
  obtain ⟨j,_,hj⟩ := (MX.pow_bij k 1 (by decide)).2.2 h1
  have h2 : 2^(j+1) ≡ 1 [MOD 3^(k+1)] := by
    change 2^(j+1)*1 % 3^(k+1) = 1 at hj
    rw [mul_one] at hj
    exact hj.trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp h1).1)).symm
  have hp := MX.pow_bij k (2^j*1) (MX.pow_unit j 1 (by decide))
  refine Eq.trans ?_ (units_cancel k hx hy)
  refine sum_nbij _ (fun _ hi => hp.1 hi) hp.2.1 hp.2.2 ?_
  intro i _
  have he : 2^(i+1)*(2^j*1) % 3^(k+1) = 2^i % 3^(k+1) := by
    rw [mul_one,pow_succ (2:ℕ) i,mul_assoc,← pow_succ']
    simpa only [mul_one,Nat.ModEq] using h2.mul_left (2^i)
  dsimp only
  rw [he,← ep_residue (M:=3^(k+1)) (x:=x) (by push_cast; exact hx)]
  push_cast
  rfl

/-- 一个长度为 H 的自由位置给出的相位正交条件。 -/
def Sep (A H k : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ i ∈ range A, ∀ j ∈ range A, i ≠ j → ∀ l < k, ∀ v : ℕ,
    (∑ s ∈ range H, ep ((3^l*2^v*(y i-y j))*2^s)) = 0

lemma sep_of_gap {d : ℕ} {y : ℕ → ℝ} (hd : k ≤ d)
    (hg : ∀ i ∈ range A, ∀ j ∈ range A, i ≠ j →
      ∃ c : ℤ, (y i-y j)*3^(d+1) = c ∧ ¬(3:ℤ)^(d+1-k) ∣ c) :
    Sep A (2*3^d) k y := by
  intro i hi j hj hij l hl v
  obtain ⟨c,hc,hnd⟩ := hg i hi j hj hij
  have e : 3^l*2^v*(y i-y j)*3^(d+1) = (↑(3^l*2^v*c:ℤ):ℝ) := by
    push_cast; rw [← hc]; ring
  apply cycle_cancel d
  · rw [e,ep_int]
  intro ha
  have g : 3^l*2^v*(y i-y j)*3*3^(d-l) = (↑(2^v*c:ℤ):ℝ) := by
    push_cast; rw [← hc]
    conv_rhs => rw [show d+1=l+(d-l)+1 by omega,pow_succ,pow_add]
    ring
  have t := (integral_iff _ _ _ g).mp ((ep_iff _).mp ha)
  exact hnd (dvd_trans (pow_dvd_pow _ (by omega : d+1-k ≤ d-l))
    ((cop32 (d-l) v).dvd_of_dvd_mul_left t))

lemma Sep.scale {y : ℕ → ℝ} {j l : ℕ} (hs : Sep A H k y) (hl : j+l ≤ k) (v : ℕ) :
    Sep A H j (fun i => 3^l*2^v*y i) := by
  intro i hi a ha hia u hu b
  refine Eq.trans ?_ (hs i hi a ha hia (u+l) (by omega) (b+v))
  refine sum_congr rfl fun s _ => ?_
  rw [pow_add,pow_add]
  congr 1
  ring

lemma ep_conj (x y : ℝ) : ep x * conj (ep y) = ep (x-y) := by
  rw [← Complex.inv_eq_conj (ep_norm y),ep_sub,div_eq_mul_inv]

lemma sep_dot {y : ℕ → ℝ} (hs : Sep A H k y) (hk : 0 < k)
    {i j : ℕ} (hi : i ∈ range A) (hj : j ∈ range A) :
    (∑ s ∈ range H, ep (y i*2^s) * conj (ep (y j*2^s))) =
      if j = i then (H:ℂ) else 0 := by
  simp_rw [ep_conj,← sub_mul]
  split
  next h => subst j; simp [ep_zero]
  next h => simpa only [pow_zero,one_mul] using hs i hi j hj (Ne.symm h) 0 hk 0

lemma bessel {y : ℕ → ℝ} (hs : Sep A H k y) (hk : 0 < k) :
    ∑ i ∈ range A, ‖amp 1 H (y i)‖^2 ≤ (H:ℝ)^2 := by
  let w := fun i => amp 1 H (y i)
  let z := fun s : ℕ => ∑ i ∈ range A, ep (y i*2^s) * conj (w i)
  let P := ∑ i ∈ range A, ‖w i‖^2
  have hp : 0 ≤ P := sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : ∑ s ∈ range H, z s = (P:ℂ) := by
    unfold z P
    rw [sum_comm,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,← amp_one,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  have ht : ∑ s ∈ range H, ‖z s‖^2 = H * P := by
    have he (i : ℕ) (hi : i ∈ range A) :
        ∑ s ∈ range H, ep (y i*2^s) * conj (z s) = H * w i := by
      unfold z
      simp only [map_sum,map_mul,starRingEnd_self_apply,mul_sum,← mul_assoc]
      rw [sum_comm,sum_eq_single_of_mem i hi]
      · rw [← sum_mul,sep_dot hs hk hi hi,ite_eq_left rfl]
      · intro j hj hji
        rw [← sum_mul,sep_dot hs hk hi hj,ite_eq_right hji,zero_mul]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    calc
      _ = ∑ i ∈ range A, (∑ s ∈ range H, ep (y i*2^s) * conj (z s)) * conj (w i) := by
        simp_rw [sum_mul]
        rw [sum_comm (s:=range A)]
        apply sum_congr rfl
        intro s _
        conv_lhs => lhs; unfold z
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
      _ = _ := by
        unfold P
        rw [Complex.ofReal_sum,mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [he _ hi,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_assoc]
  have h1 := norm_sum_le (range H) z
  rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq (range H) (fun _ => (1:ℝ)) (fun s => ‖z s‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,ht] at h2
  change P ≤ _
  by_contra! h3
  have h4 := (sq_le_sq₀ hp (by positivity)).mpr h1
  nlinarith only [h3,h4,h2,mul_pos (sub_pos.mpr h3) (lt_of_le_of_lt (sq_nonneg _) h3)]

end SubBias
