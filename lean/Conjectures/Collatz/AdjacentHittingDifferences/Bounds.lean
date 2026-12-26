import Conjectures.Collatz.AdjacentHittingDifferences.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.Collatz.AdjacentHittingDifferences.Tiling
import Mathlib.Algebra.BigOperators.Field

-- Fees
section
namespace FirstStops

def ratioQ (c x h : ℕ) : ℚ :=
  (3 * (2 : ℚ)^h) / divPart c h x

theorem pos_part {x c : ℕ} (h : c < 3*x) (k : ℕ) :
    0 < (divPart c k x : ℚ) := by
  have v : 0 < 3*x-c := by omega
  unfold divPart
  positivity

theorem pos_ratio {x c : ℕ} (h : c < 3*x) (k : ℕ) :
    0 < ratioQ c x k := by
  have v := pos_part h k
  unfold ratioQ
  exact div_pos (by positivity) v

def fee (c k x d y : ℕ) : ℚ :=
  (lost c k x d y : ℚ) / divPart c k x

theorem ratio_step {c x y k d t : ℕ}
    (hx : c<3*x) (hy : c<3*y)
    (h : path d y=path k x) (hd : d≤k) :
    ratioQ c x (k+t) ≤ ratioQ c y (d+t) * (1 + fee c k x d y) := by
  have dx : (divPart c (k+t) x : ℚ) = (3:ℚ)^(odds t (path k x)) * divPart c k x := by
    unfold divPart
    rw [odds_add,Nat.pow_add]
    push_cast
    ring
  have dy : (divPart c (d+t) y : ℚ) = (3:ℚ)^(odds t (path k x)) * divPart c d y := by
    unfold divPart
    rw [odds_add,h,Nat.pow_add]
    push_cast
    ring
  have bound : (2:ℚ)^(k-d) * divPart c d y ≤
      (divPart c k x:ℚ) + lost c k x d y := by
    exact_mod_cast local_cost hx.le hy.le h hd
  have px := pos_part hx k
  have py := pos_part hy d
  unfold ratioQ fee
  rw [dx,dy,show k+t=k-d+(d+t) by omega,pow_add]
  field_simp
  linarith only [bound]

end FirstStops
end

-- FeeTrace
section
namespace FirstStops

def hasExit (valid : ℕ → Prop) (c x : ℕ) (cost : ℕ → ℚ) : Prop :=
  ∃ k d y : ℕ, d<k ∧ valid y ∧ 2<path k x ∧ path d y=path k x ∧
    fee c k x d y ≤ cost x

def smallTotal (domain : ℕ → Prop) (cost : ℕ → ℚ) (B : ℚ) :=
  ∀ s : Finset ℕ, (∀ n ∈ s, domain n) → (∑ i ∈ s, cost i) ≤ B

theorem trace_paid {c M : ℕ} {valid : ℕ → Prop} {cost : ℕ → ℚ}
    {L U B : ℚ} (hu : 0<U) (space : L+U*B ≤ U)
    (big : ∀ x, valid x → c<3*x)
    (low : ∀ x h, valid x → x<M → finish x h → ratioQ c x h ≤ L)
    (go : ∀ x, valid x → M≤x → hasExit valid c x cost)
    (total : smallTotal (fun i => valid i ∧ M≤i) cost B)
    {x h : ℕ} (hx : valid x) (p : finish x h) :
    ∃ s : Finset ℕ, (∀ i ∈ s, (valid i ∧ M≤i) ∧ ∃ t, t≤h ∧ finish i t) ∧
      ratioQ c x h ≤ L + U * ∑ i ∈ s, cost i := by
  induction h using Nat.strongRecOn generalizing x with
  | ind h ih =>
    by_cases e : x<M
    · refine ⟨∅,by simp,?_⟩
      simpa using low x h hx e p
    obtain ⟨k,d,y,hd,hy,hz,he,hw⟩ := go x hx (by omega)
    obtain ⟨t,rfl,hf,ht⟩ := shorter p hz he hd
    obtain ⟨s,hs,b⟩ := ih (d+t) ht hy hf
    have hxs : x ∉ s := by
      intro h
      obtain ⟨t',ht',hp⟩ := (hs x h).2
      have eq := finish_unique p hp
      omega
    refine ⟨insert x s,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | a
      · exact ⟨⟨hx,by omega⟩,_,le_rfl,p⟩
      obtain ⟨w,j,u,v⟩ := hs i a
      exact ⟨w,j,by omega,v⟩
    · have htot := total s (fun i a => (hs i a).1)
      have limit : ratioQ c y (d+t) ≤ U :=
        b.trans ((add_le_add_right (mul_le_mul_of_nonneg_left htot hu.le) _).trans space)
      have step := ratio_step (t:=t) (big _ hx) (big _ hy) he hd.le
      have nonneg : 0 ≤ fee c k x d y :=
        div_nonneg (by positivity) (pos_part (big _ hx) _).le
      have hsub := mul_le_mul limit hw nonneg hu.le
      rw [Finset.sum_insert hxs]
      linarith only [step,b,hsub]

theorem trace_bound {c M : ℕ} {valid : ℕ → Prop} {cost : ℕ → ℚ}
    {L U B : ℚ} (hu : 0<U) (space : L+U*B ≤ U)
    (big : ∀ x, valid x → c<3*x)
    (low : ∀ x h, valid x → x<M → finish x h → ratioQ c x h ≤ L)
    (go : ∀ x, valid x → M≤x → hasExit valid c x cost)
    (total : smallTotal (fun i => valid i ∧ M≤i) cost B)
    {x h : ℕ} (hx : valid x) (p : finish x h) : ratioQ c x h ≤ U := by
  obtain ⟨s,hs,b⟩ := trace_paid hu space big low go total hx p
  have v := total s (fun i a => (hs i a).1)
  exact b.trans ((add_le_add_right (mul_le_mul_of_nonneg_left v hu.le) _).trans space)

end FirstStops
end

-- FeeBands
section
namespace FirstStops
open Finset

def band (A k : ℕ) := 2^k * A
def layer (A x : ℕ) := Nat.log2 (x/A)

theorem band_mono {k j : ℕ} (A : ℕ) (h : k≤j) : band A k ≤ band A j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem le_layer {A x k : ℕ} (ha : 0<A) (hx : band A k ≤ x) : k≤layer A x := by
  have ht : 2^k ≤ x/A := (Nat.le_div_iff_mul_le ha).mpr hx
  have hf := Nat.pow_pos (n:=k) (by decide : 0<2)
  exact Nat.le_of_not_lt fun e => Nat.not_lt_of_ge ht ((Nat.log2_lt (by omega : x/A≠0)).mp e)

theorem layer_eq {A x k : ℕ} (ha : 0<A) (h : x ∈ Ico (band A k) (band A (k+1))) :
    layer A x=k := by
  obtain ⟨hx,hy⟩ := mem_Ico.mp h
  have e := le_layer ha hx
  have ht : 2^k ≤ x/A := (Nat.le_div_iff_mul_le ha).mpr hx
  have hf := Nat.pow_pos (n:=k) (by decide : 0<2)
  have r : layer A x < k+1 :=
    (Nat.log2_lt (by omega : x/A≠0)).mpr ((Nat.div_lt_iff_lt_mul ha).mpr hy)
  omega

theorem mem_layer {A x k : ℕ} (ha : 0<A) (hx : band A k ≤ x) :
    x ∈ Ico (band A (layer A x)) (band A (layer A x+1)) := by
  have ht : 2^k ≤ x/A := (Nat.le_div_iff_mul_le ha).mpr hx
  have hf := Nat.pow_pos (n:=k) (by decide : 0<2)
  have np : x/A ≠ 0 := by omega
  exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le ha).mp (Nat.log2_self_le np),
    (Nat.div_lt_iff_lt_mul ha).mp ((Nat.log2_lt np).mp (Nat.lt_succ_self _))⟩

def charged (A : ℕ) (pay : ℕ → ℕ → ℚ) (x : ℕ) := pay (layer A x) x

theorem budget_bands {A K : ℕ} {valid : ℕ → Prop}
    {pay : ℕ → ℕ → ℚ} {reserve : ℕ → ℚ}
    (ha : 0<A)
    (ht : ∀ k, K≤k → 0 ≤ reserve k)
    (hp : ∀ k, K≤k → ∀ x ∈ Ico (band A k) (band A (k+1)), 0 ≤ pay k x)
    (one : ∀ k, K≤k → (∑ x ∈ Ico (band A k) (band A (k+1)), pay k x) +
      reserve (k+1) ≤ reserve k) :
    smallTotal (fun i => valid i ∧ band A K ≤ i) (charged A pay) (reserve K) := by
  have b (j : ℕ) (hj : K≤j) :
      (∑ x ∈ Ico (band A K) (band A j), charged A pay x) + reserve j ≤ reserve K := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [← sum_Ico_consecutive _ (band_mono A hj) (band_mono A (Nat.le_succ j)),add_assoc]
      refine le_trans (add_le_add le_rfl ?_) ih
      have u : (∑ x ∈ Ico (band A j) (band A (j+1)), charged A pay x) =
          ∑ x ∈ Ico (band A j) (band A (j+1)), pay j x := by
        refine sum_congr rfl ?_
        intro x hx
        unfold charged
        rw [layer_eq ha hx]
      rw [u]
      exact one j hj
  intro s hs
  obtain ⟨n,hn⟩ := exists_le s
  have hb : n < band A (K+n) := lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1<2))
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left n K))
      (Nat.le_mul_of_pos_right _ ha))
  apply le_trans _ (le_trans (le_add_of_nonneg_right (ht (K+n) (by omega)))
    (b (K+n) (by omega)))
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun x hx => mem_Ico.mpr ⟨(hs x hx).2,lt_of_le_of_lt (hn x hx) hb⟩
  · intro x hx _
    have h := (mem_Ico.mp hx).1
    exact hp _ (le_layer ha h) x (mem_layer ha h)

end FirstStops
end

-- FeeBlocks
section
namespace FirstStops
open Finset

def headroom (D t : ℕ) : ℚ := 3*(D:ℚ)*t-1

def bill (D M : ℕ) : ℚ :=
  ∑ i ∈ range M, (headroom D (M+i))⁻¹

def installment (c : ℕ) (mass : ℕ → ℕ → ℚ) (k x : ℕ) : ℚ :=
  mass k x / ((3:ℚ)*x-c)

theorem band_mul (k D t : ℕ) : band (D*t) k = band D k * t := by
  unfold band
  rw [Nat.mul_assoc]

theorem headroom_pos {D t : ℕ} (hd : 0<D) (ht : 0<t) : 0 < headroom D t := by
  have w : (1:ℚ) ≤ (D:ℚ)*t := by exact_mod_cast Nat.mul_pos hd ht
  unfold headroom
  linarith

theorem bill_pos {D M : ℕ} (hd : 0<D) (hm : 0<M) : 0 ≤ bill D M :=
  sum_nonneg fun _ _ => inv_nonneg.mpr (headroom_pos hd (by omega)).le

theorem invoice {D t k c x : ℕ} (hc : c ≤ 2^k)
    (hx : band (D*t) k ≤ x) :
    (2:ℚ)^k * headroom D t ≤ 3*(x:ℚ)-c := by
  have he : (2:ℚ)^k * ((D:ℚ)*t) ≤ x := by exact_mod_cast hx
  have h : (c:ℚ) ≤ (2:ℚ)^k := by exact_mod_cast hc
  unfold headroom
  linarith only [he,h]

theorem block_limit {D k c t : ℕ} {mass : ℕ → ℕ → ℚ} {u : ℚ}
    (hd : 0<D) (ht : 0<t) (hc : c≤2^k) (hn : ∀ x, 0 ≤ mass k x)
    (bound : ∑ x ∈ Ico (band (D*t) k) (band (D*(t+1)) k), mass k x ≤ (2:ℚ)^k * u) :
    ∑ x ∈ Ico (band (D*t) k) (band (D*(t+1)) k), installment c mass k x ≤
      u * (headroom D t)⁻¹ := by
  let a := (2:ℚ)^k * headroom D t
  have ha : 0<a := mul_pos (by positivity) (headroom_pos hd ht)
  calc
    _ ≤ ∑ x ∈ Ico (band (D*t) k) (band (D*(t+1)) k), mass k x * a⁻¹ := by
      apply sum_le_sum
      intro x hx
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (hn x) ha (invoice hc (mem_Ico.mp hx).1)
    _ ≤ ((2:ℚ)^k*u) * a⁻¹ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right bound (inv_nonneg.mpr ha.le)
    _ = _ := by
      have p := headroom_pos hd ht
      unfold a
      field_simp

theorem shell_limit {D M k c : ℕ} {mass : ℕ → ℕ → ℚ} {u : ℚ}
    (hd : 0<D) (hm : 0<M) (hc : c≤2^k) (hn : ∀ x, 0 ≤ mass k x)
    (bound : ∀ t, ∑ x ∈ Ico (band (D*t) k) (band (D*(t+1)) k), mass k x ≤ (2:ℚ)^k * u) :
    ∑ x ∈ Ico (band (D*M) k) (band (D*M) (k+1)), installment c mass k x ≤
      u * bill D M := by
  have partial_sum (n : ℕ) :
      (∑ x ∈ Ico (band (D*M) k) (band (D*(M+n)) k), installment c mass k x) ≤
        u * ∑ i ∈ range n, (headroom D (M+i))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have q : band (D*M) k ≤ band (D*(M+n)) k := by
        rw [band_mul,band_mul]
        exact Nat.mul_le_mul_left _ (by omega)
      have r : band (D*(M+n)) k ≤ band (D*(M+n+1)) k := by
        rw [band_mul,band_mul]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.add_assoc,← sum_Ico_consecutive _ q r,sum_range_succ,mul_add u]
      exact add_le_add ih (block_limit (t:=M+n) hd (by omega) hc hn (bound (M+n)))
  have he : band (D*M) (k+1) = band (D*(M+M)) k := by
    unfold band
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_two]
  rw [he]
  exact partial_sum M

theorem tail_bills {D M K c : ℕ} {mass : ℕ → ℕ → ℚ} {u : ℕ → ℚ} {valid : ℕ → Prop}
    (hd : 0<D) (hm : 0<M) (hc : c≤2^K)
    (hn : ∀ k, K≤k → ∀ x, 0 ≤ mass k x)
    (hu : ∀ k, K≤k → 0 ≤ u k)
    (bound : ∀ k, K≤k → ∀ t,
      ∑ x ∈ Ico (band (D*t) k) (band (D*(t+1)) k), mass k x ≤
        (2:ℚ)^k * (u k - u (k+1))) :
    smallTotal (fun i => valid i ∧ band (D*M) K ≤ i)
      (charged (D*M) (installment c mass)) (u K * bill D M) := by
  have h : 0 ≤ bill D M := bill_pos hd hm
  have hv (k : ℕ) (hk : K≤k) : c≤2^k := hc.trans (Nat.pow_le_pow_right (by decide) hk)
  apply budget_bands (reserve:=fun k => u k * bill D M)
    (Nat.mul_pos hd hm) (fun k hk => mul_nonneg (hu k hk) h)
  · intro k hk x hx
    have r := invoice (hv k hk) (mem_Ico.mp hx).1
    exact div_nonneg (hn k hk x) (le_trans (mul_pos (by positivity) (headroom_pos hd hm)).le r)
  · intro k hk
    have e := shell_limit hd hm (hv k hk) (hn k hk) (bound k hk)
    linarith only [e]

end FirstStops
end

-- FeeWalk
section
namespace FirstStops
open Finset

variable {S : Type} (δ : S → ℕ → S)

def follow : ℕ → S → ℕ → S
  | 0,s,_ => s
  | k+1,s,x => follow k (δ s (bit x)) (jump x)

def average (f : S → ℚ) : ℕ → S → ℚ
  | 0,s => f s
  | k+1,s => (average f k (δ s 0) + average f k (δ s 1))/2

theorem follow_succ (k : ℕ) (s : S) (x : ℕ) :
    follow δ (k+1) s x = δ (follow δ k s x) (bit (path k x)) := by
  induction k generalizing s x with
  | zero => rfl
  | succ k ih => rw [follow,ih,follow,path]

theorem binarySum (f : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

theorem bit_double (x v : ℕ) : bit (x+2*v)=bit x := by unfold bit; omega

theorem jump_double (x v : ℕ) : jump (x+2*v)=jump x+3^(bit x)*v := by
  have h := jump_eq (x+2*v)
  rw [bit_double,Nat.mul_add,← Nat.add_right_comm,← jump_eq] at h
  rw [show 3^(bit x)*(2*v) = 2*(3^(bit x)*v) by ac_rfl] at h
  omega

theorem prog_jump (k d x i : ℕ) (s : S) :
    follow δ (k+1) s (x+d*(2*i)) =
      follow δ k (δ s (bit x)) (jump x + (3^(bit x)*d)*i) := by
  rw [show d*(2*i)=2*(d*i) by ac_rfl,follow,bit_double,jump_double,Nat.mul_assoc]

theorem odd_stride {d : ℕ} (hd : d % 2=1) (x : ℕ) : (3^(bit x)*d) % 2=1 := by
  have h : bit x=0 ∨ bit x=1 := by unfold bit;omega
  rcases h with h|h <;> rw [h] <;> norm_num <;> omega

theorem binary_mean {d : ℕ} (hd : d % 2=1) (f : S → ℚ) (k x : ℕ) (s : S) :
    ∑ i ∈ range (2^k), f (follow δ k s (x+d*i)) =
      (2:ℚ)^k * average δ f k s := by
  induction k generalizing d x s with
  | zero => simp [follow,average]
  | succ k ih =>
    rw [Nat.pow_succ',binarySum]
    have h (i : ℕ) : x + d*(2*i+1) = x+d+d*(2*i) := by ring
    simp only [h, prog_jump]
    rw [ih (odd_stride hd x),ih (odd_stride hd (x+d)),average,pow_succ]
    have par : (bit x=0 ∧ bit (x+d)=1) ∨ (bit x=1 ∧ bit (x+d)=0) := by
      unfold bit;omega
    rcases par with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;> rw [h₀,h₁] <;> ring

theorem mean_drift (f v : S → ℚ)
    (h : ∀ s, f s + (v (δ s 0)+v (δ s 1))/2 ≤ v s) (k : ℕ) (s : S) :
    average δ f k s ≤ average δ v k s - average δ v (k+1) s := by
  induction k generalizing s with
  | zero => simpa [average,le_sub_iff_add_le] using h s
  | succ k ih =>
    rw [average,average,average]
    linarith only [ih (δ s 0), ih (δ s 1)]

theorem mean_nonneg {f : S → ℚ} (h : ∀ s, 0≤f s) (k : ℕ) (s : S) :
    0 ≤ average δ f k s := by
  induction k generalizing s with
  | zero => exact h s
  | succ k ih =>
    rw [average]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

end FirstStops
end

-- FeeCensus
section
namespace FirstStops
open Finset
variable {S : Type} (δ : S → ℕ → S) (f : S → ℚ) (start : ℕ → S)

def unitMass (k x : ℕ) : ℚ :=
  if x % 3=0 then 0 else f (follow δ k (start (x % 3)) x)

def pairMean (k : ℕ) : ℚ :=
  average δ f k (start 1) + average δ f k (start 2)

theorem ternarySum (g : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (3*n), g i = (∑ i ∈ range n, g (3*i)) +
      (∑ i ∈ range n, g (3*i+1)) + ∑ i ∈ range n, g (3*i+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ, sum_range_succ]
    ring

theorem mass_sum (t k : ℕ) :
    ∑ x ∈ Ico (band (3*t) k) (band (3*(t+1)) k), unitMass δ f start k x =
      (2:ℚ)^k * pairMean δ f start k := by
  let a := 2^k*t
  have dif : band (3*(t+1)) k - band (3*t) k = 3*2^k := by
    unfold band
    rw [Nat.mul_add, Nat.mul_add, Nat.add_sub_cancel_left, Nat.mul_one,Nat.mul_comm]
  have eq : band (3*t) k = 3*a := by unfold band a;ring
  have h₀ (i : ℕ) : unitMass δ f start k (3*a+3*i) = 0 := by
    simp [unitMass,show (3*a+3*i) % 3=0 by omega]
  have h₁ (i : ℕ) : unitMass δ f start k (3*a+(3*i+1)) =
      f (follow δ k (start 1) (3*a+1+3*i)) := by
    simp [unitMass,show (3*a+(3*i+1)) % 3=1 by omega,show 3*a+1+3*i=3*a+(3*i+1) by omega]
  have h₂ (i : ℕ) : unitMass δ f start k (3*a+(3*i+2)) =
      f (follow δ k (start 2) (3*a+2+3*i)) := by
    simp [unitMass,show (3*a+(3*i+2)) % 3=2 by omega,show 3*a+2+3*i=3*a+(3*i+2) by omega]
  rw [sum_Ico_eq_sum_range,dif,eq,ternarySum]
  simp only [h₀,h₁,h₂,sum_const_zero,zero_add]
  rw [binary_mean δ (by decide : 3 % 2=1),binary_mean δ (by decide : 3 % 2=1),pairMean,mul_add]

theorem certify_total {c M K : ℕ} {valid : ℕ → Prop} {v : S → ℚ}
    (hn : ∀ s, 0 ≤ f s) (hv : ∀ s, 0 ≤ v s)
    (drift : ∀ s, f s + (v (δ s 0)+v (δ s 1))/2 ≤ v s)
    (hm : 0<M) (hc : c≤2^K) :
    smallTotal (fun i => valid i ∧ band (3*M) K ≤ i)
      (charged (3*M) (installment c (unitMass δ f start)))
      (pairMean δ v start K * bill 3 M) := by
  apply tail_bills (u:=pairMean δ v start) (by decide) hm hc
  · intro k _ x
    unfold unitMass
    split
    · exact le_rfl
    · exact hn _
  · intro k _
    exact add_nonneg (mean_nonneg δ hv k _) (mean_nonneg δ hv k _)
  · intro k _ t
    rw [mass_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold pairMean
    linarith only [mean_drift δ f v drift k (start 1),mean_drift δ f v drift k (start 2)]

end FirstStops
end

-- FeeUnit
section
namespace FirstStops

def unitAbove (a x : ℕ) := a≤x ∧ x % 3≠0

theorem ratio_integral {c x h : ℕ} (hc : c<3*x)
    (bound : ratioQ c x h < 4/3) : 9*2^h < 4*divPart c h x := by
  have q := (div_lt_iff₀ (pos_part hc h)).mp bound
  have p : (9:ℚ)*2^h < 4*(divPart c h x : ℚ) := by linarith only [q]
  exact_mod_cast p

theorem odd_back_margin {x h c : ℕ} (hx : 16≤x) (ho : x % 2=1)
    (hlo : 6≤c) (hc : c<3*jump x) (b : ratioQ c (jump x) h < 4/3) :
    margin x (h+1) := by
  have hh := ratio_integral hc b
  have ev : bit x=1 := ho
  have v := jump_eq x
  rw [ev,Nat.pow_one] at v
  have le : 2*(3*jump x-c) ≤ 9*(x-1) := by omega
  unfold margin
  rw [Nat.pow_succ,odds,ev,Nat.pow_add,Nat.pow_one]
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  calc
    _ = 2*(9*2^h) := by ring
    _ < 2*(4*divPart c h (jump x)) := Nat.mul_lt_mul_of_pos_left hh (by decide)
    _ = 4*3^(odds h (jump x))*(2*(3*jump x-c)) := by unfold divPart;ring
    _ ≤ 4*3^(odds h (jump x))*(9*(x-1)) := Nat.mul_le_mul_left _ le
    _ = _ := by ring

theorem keep_even {x h : ℕ} (he : x % 2=0) (b : margin (jump x) h) : margin x (h+1) := by
  have ev : bit x=0 := he
  have v := jump_eq x
  rw [ev,Nat.pow_zero] at v
  unfold margin at *
  rw [Nat.pow_succ,odds,ev,Nat.zero_add]
  calc
    _ = 3*2^h*2 := by ring
    _ < 4*(jump x-1)*3^(odds h (jump x))*2 := Nat.mul_lt_mul_of_pos_right b (by decide)
    _ = 4*(2*(jump x-1))*3^(odds h (jump x)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem all_from_units {a c : ℕ} (ha : a≤65536) (hc : c<3*a) (hlo : 6≤c)
    (bound : ∀ x h, unitAbove a x → finish x h → ratioQ c x h < 4/3)
    {x h : ℕ} (hx : 16≤x) (p : finish x h) : margin x h := by
  induction h generalizing x with
  | zero => have := finish_zero p;omega
  | succ h ih =>
    by_cases lo : x≤65536
    · exact low_margin hx lo p
    have pf := (finish_tail p).2
    have e := jump_eq x
    by_cases ev : x % 2=0
    · rw [show bit x=0 from ev,Nat.pow_zero] at e
      exact keep_even ev (ih (by omega) pf)
    · have ho : bit x=1 := by unfold bit;omega
      rw [ho,Nat.pow_one] at e
      have u : unitAbove a (jump x) := by unfold unitAbove;omega
      exact odd_back_margin hx ho hlo (by omega) (bound _ _ u pf)

theorem law_from_units {a c B : ℕ} {L : ℚ} {cost : ℕ → ℚ} {u : ℚ}
    (ha : a≤65536) (hc : c<3*a) (hlo : 6≤c) (room : L + (4/3)*u < 4/3)
    (low : ∀ x h, unitAbove a x → x<B → finish x h → ratioQ c x h ≤ L)
    (go : ∀ x, unitAbove a x → B≤x → hasExit (unitAbove a) c x cost)
    (total : smallTotal (fun i => unitAbove a i ∧ B≤i) cost u)
    (n t t' : ℕ) (hn : 0<n) (p : hits n t) (q : hits (n+1) t') : law n t t' := by
  refine reduction (fun _ _ hx pf => all_from_units ha hc hlo ?_ hx pf) n t t' hn p q
  intro x h h₀ h₁
  have big (z : ℕ) (hz : unitAbove a z) : c<3*z :=
    lt_of_lt_of_le hc (Nat.mul_le_mul_left _ hz.1)
  obtain ⟨s,hs,b⟩ := trace_paid (by norm_num) room.le big low go total h₀ h₁
  have v := total s (fun i a => (hs i a).1)
  exact lt_of_le_of_lt (b.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℚ)≤4/3)) _)) room

end FirstStops
end

-- FeeSafe
section
namespace FirstStops

theorem unit_step {x : ℕ} (hx : x % 3≠0) : jump x % 3≠0 := by
  have h := jump_eq x
  have p : bit x=0 ∨ bit x=1 := by unfold bit;omega
  rcases p with p|p
  · rw [p,Nat.pow_zero] at h
    omega
  · rw [p,Nat.pow_one] at h
    omega

theorem unit_path {x : ℕ} (hx : x % 3≠0) (k : ℕ) : path k x % 3≠0 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (unit_step hx)

theorem small_increase {c i x : ℕ} (hc : 3≤c)
    (h : c*2^i ≤ incPart c i x) (v : incPart c i x ≤ c*4^(odds i x)) :
    incPart c (i+1) x ≤ c*4^(odds (i+1) x) := by
  have p : bit (path i x)=0 ∨ bit (path i x)=1 := by unfold bit;omega
  rw [inc_succ,odds_succ]
  rcases p with p|p
  · simpa [p] using v
  · have e := Nat.mul_le_mul_right (2^i) hc
    rw [p,Nat.pow_one,Nat.mul_one,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem ample_point {i k x c A D N : ℕ} (hc : 3≤c)
    (h : c*2^i ≤ incPart c i x) (v : incPart c i x ≤ c*4^(odds i x))
    (hx : band D k ≤ x) (hi : i+1≤k) (hN : 2*N+1≤k) (ha : A≤D*2^N) :
    A ≤ path (i+1) x := by
  have a : 2^i ≤ 2^(2*odds i x) := by
    rw [Nat.pow_mul,show (2:ℕ)^2=4 by decide]
    exact Nat.le_of_mul_le_mul_left (h.trans v) (by omega : 0<c)
  have b : i ≤ 2*odds i x := by
    by_contra! he
    exact Nat.not_lt_of_le a (Nat.pow_lt_pow_right (by decide : 1<2) he)
  have f : odds i x ≤ odds (i+1) x := by rw [odds_succ];omega
  have hh : i+1+N ≤ k+odds (i+1) x := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(i+1))
  calc
    _ ≤ 2^(i+1)*(D*2^N) := Nat.mul_le_mul_left _ ha
    _ = D*2^(i+1+N) := by rw [Nat.pow_add 2 (i+1) N]; ac_rfl
    _ ≤ D*2^(k+odds (i+1) x) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh)
    _ = 2^(odds (i+1) x)*band D k := by unfold band;rw [Nat.pow_add];ac_rfl
    _ ≤ 3^(odds (i+1) x)*x := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hx
    _ ≤ _ := path_lower _ _

theorem forward_fee {x c j : ℕ} :
    fee c j x 0 (path j x) =
      ((incPart c j x-2^j*c:ℕ):ℚ) / divPart c j x := by
  unfold fee lost
  simp [incPart,odds,offset]

theorem avoid_zero {A x c D k N : ℕ} {cost : ℕ → ℚ}
    (h : ¬hasExit (unitAbove A) c x cost) (hc : 3≤c)
    (hx : band D k ≤ x) (hN : 2*N+1≤k) (ha : A≤D*2^N) (hA : 2<A)
    (hu : x % 3≠0) (hp : 0≤cost x)
    (j : ℕ) (hj : j≤k) :
    c*2^j ≤ incPart c j x ∧ incPart c j x ≤ c*4^(odds j x) ∧ A≤path j x := by
  induction j with
  | zero =>
    have hlt := Nat.pow_le_pow_right (by decide : 0<2) (by omega : N≤k)
    have hxa : A≤x := ha.trans ((Nat.mul_le_mul_left D hlt).trans
      ((Nat.mul_comm _ _).le.trans hx))
    simp [path,incPart,odds,offset,hxa]
  | succ i ih =>
    obtain ⟨p,q,_⟩ := ih (by omega)
    have hsafe := ample_point hc p q hx hj hN ha
    refine ⟨?_,small_increase hc p q,hsafe⟩
    by_contra! e
    apply h
    refine ⟨i+1,0,path (i+1) x,by omega,⟨hsafe,unit_path hu _⟩,by omega,rfl,?_⟩
    rw [forward_fee,Nat.mul_comm (2^(i+1)),Nat.sub_eq_zero_of_le e.le,Nat.cast_zero,zero_div]
    exact hp

end FirstStops
end

-- FeeLower
section
namespace FirstStops

theorem fee_scale {x c j w t : ℕ}
    (hc : c < 3*x) (ht : 0 < t)
    (small : t*incPart c j x ≤ t*2^j*c + w*3^(odds j x)) :
    fee c j x 0 (path j x) ≤ ((w:ℚ)/t) / (3*x-c:ℚ) := by
  have d : (0:ℚ)<3*x-c := sub_pos.mpr (by exact_mod_cast hc)
  have h : (0:ℚ)<(t:ℚ) := by positivity
  have v : t*(incPart c j x-2^j*c) ≤ w*3^(odds j x) := by
    rw [Nat.mul_sub,← Nat.mul_assoc]
    omega
  have r : (t:ℚ)*((incPart c j x-2^j*c:ℕ):ℚ) ≤ (w:ℚ)*3^(odds j x) := by
    exact_mod_cast v
  rw [forward_fee,divPart,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hc.le,Nat.cast_mul]
  push_cast
  field_simp
  linarith only [r]

theorem must_pay {A x c D k N w t : ℕ} {cost : ℕ → ℚ}
    (h : ¬hasExit (unitAbove A) c x cost) (hc : 3≤c) (hd : c<3*x)
    (hx : band D k ≤ x) (hN : 2*N+1≤k) (ha : A≤D*2^N) (hA : 2<A)
    (hu : x % 3≠0) (ht : 0<t) (hp : ((w:ℚ)/t) / (3*x-c:ℚ) ≤ cost x)
    (j : ℕ) (hpos : 0<j) (hj : j≤k) :
    t*2^j*c + w*3^(odds j x) < t*incPart c j x := by
  have hh : (0:ℚ) < 3*x-c := sub_pos.mpr (by exact_mod_cast hd)
  have pos : 0≤cost x := le_trans (div_nonneg (by positivity) hh.le) hp
  have a := (avoid_zero h hc hx hN ha hA hu pos j hj).2.2
  by_contra! e
  exact h ⟨j,0,path j x,hpos,⟨a,unit_path hu _⟩,by omega,rfl,(fee_scale hd ht e).trans hp⟩

def credit (c t r i x : ℕ) := t*incPart c i x - r*3^(odds i x)

theorem payment_floor {c t r w k x : ℕ} (hr : r≤w)
    (survive : ∀ j, 0<j → j≤k → t*2^j*c + w*3^(odds j x) < t*incPart c j x)
    (j : ℕ) (hj : 0<j) (hu : j≤k) : t*2^j*c < credit c t r j x := by
  have a := survive j hj hu
  have b := Nat.mul_le_mul_right (3^(odds j x)) hr
  unfold credit
  omega

theorem credit_next {c t r i x : ℕ} (hp : 0 < credit c t r i x) :
    credit c t r (i+1) x =
      3^(bit (path i x)) * (credit c t r i x + t*2^i*bit (path i x)) := by
  unfold credit at *
  rw [inc_succ,odds_succ,Nat.pow_add]
  have base : r*3^(odds i x) ≤ t*incPart c i x := by omega
  rw [show t*(3^(bit (path i x))*(incPart c i x + 2^i*bit (path i x))) =
      3^(bit (path i x))*(t*incPart c i x+t*2^i*bit (path i x)) by ring,
      show r*(3^(odds i x)*3^(bit (path i x))) =
      3^(bit (path i x))*(r*3^(odds i x)) by ring,← Nat.mul_sub]
  congr 1
  omega

end FirstStops
end

-- HighSafe
section
namespace FirstStops.High

def payment (t r x : ℕ) : ℚ := ((r:ℚ)/t)/(3*x-6:ℚ)
def stuck (t r x : ℕ) := ¬hasExit (unitAbove 1024) 6 x (payment t r)

theorem raised {m i u : ℕ} (hm : 32≤m) (hi : i+1≤m+19) (hu : i≤2*u) :
    (2:ℕ)^(i+1)*2^18 ≤ 3^u*2^m := by
  suffices he : ((2:ℕ)^(i+1)*2^18)^2 ≤ (3^u*2^m)^2 by
    by_contra! hh
    exact Nat.not_lt_of_le he (Nat.pow_lt_pow_left hh (by decide))
  rw [← Nat.pow_add, ← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  calc
    _ ≤ 2 ^ (3*u + m*2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^3)^u * 2^(m*2) := by rw [Nat.pow_add,Nat.pow_mul 2 3]
    _ ≤ (3^2)^u * 2^(m*2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2^3≤(3:ℕ)^2) u)
    _ = _ := by rw [← Nat.pow_mul,Nat.mul_comm 2 u]

theorem advance {x i m : ℕ} (hm : 32≤m) (hx : 3*2^m ≤ x) (hi : i+1≤m+19)
    (p : 6*2^i ≤ incPart 6 i x) (q : incPart 6 i x ≤ 6*4^(odds i x)) :
    786432 ≤ path (i+1) x := by
  have a : 2^i ≤ 2^(2*odds i x) := by
    rw [Nat.pow_mul,show (2:ℕ)^2=4 by decide]
    exact Nat.le_of_mul_le_mul_left (p.trans q) (by decide : 0<6)
  have b : i ≤ 2*odds i x := by
    by_contra! he
    exact Nat.not_lt_of_le a (Nat.pow_lt_pow_right (by decide : 1<2) he)
  have f := raised (u:=odds (i+1) x) hm hi (by rw [odds_succ];omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(i+1))
  calc
    _ = 3*(2^(i+1)*2^18) := by rw [show (786432:ℕ)=3*2^18 by decide];ac_rfl
    _ ≤ 3*(3^(odds (i+1) x)*2^m) := Nat.mul_le_mul_left 3 f
    _ = 3^(odds (i+1) x)*(3*2^m) := by ac_rfl
    _ ≤ 3^(odds (i+1) x)*x := Nat.mul_le_mul_left _ hx
    _ ≤ _ := path_lower _ _

theorem backward {d y : ℕ} :
    2^d*(path d y+1) ≤ 3^d*(y+1) := by
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    have step : 2*(jump y+1) ≤ 3*(y+1) := by
      have e := jump_eq y
      have he : bit y=0 ∨ bit y=1 := by unfold bit;omega
      rcases he with h | h
      · rw [h,Nat.pow_zero] at e
        omega
      · rw [h,Nat.pow_one] at e
        omega
    rw [Nat.pow_succ',Nat.pow_succ,path,Nat.mul_assoc,Nat.mul_assoc (3^d)]
    calc
      _ ≤ 2*(3^d*(jump y+1)) := Nat.mul_le_mul_left _ ih
      _ = 3^d*(2*(jump y+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ step

theorem safe_reverse {d y : ℕ} (hd : d≤16) (h : 786432≤path d y) :
    1024 ≤ y := by
  have f := Nat.mul_le_mul_left (3^(16-d)) (backward (d:=d) (y:=y))
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hd] at f
  have g : 2^16 ≤ 3^(16-d)*2^d := by
    have a := Nat.mul_le_mul_right (2^d) (Nat.pow_le_pow_left (by decide : 2≤3) (16-d))
    rwa [← Nat.pow_add,Nat.sub_add_cancel hd] at a
  have l := (Nat.mul_le_mul g (Nat.add_le_add_right h 1)).trans f
  norm_num at l
  omega

theorem boundary {m x t r : ℕ} (h : stuck t r x) (hm : 32≤m)
    (hx : 3*2^m ≤ x) (hu : x % 3≠0) (j : ℕ) (hj : j≤m+19) :
    6*2^j ≤ incPart 6 j x ∧ incPart 6 j x ≤ 6*4^(odds j x) ∧
    786432≤path j x := by
  have b : 786432≤x := (Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 18≤m))).trans hx
  induction j with
  | zero => simp [incPart,path,odds,offset,b]
  | succ i ih =>
    obtain ⟨p,q,_⟩ := ih (by omega)
    have z := advance hm hx hj p q
    refine ⟨?_,small_increase (by decide) p q,z⟩
    by_contra! e
    apply h
    refine ⟨i+1,0,path (i+1) x,by omega,⟨by omega,unit_path hu _⟩,by omega,rfl,?_⟩
    rw [forward_fee,Nat.mul_comm (2^(i+1)),Nat.sub_eq_zero_of_le e.le,Nat.cast_zero,zero_div]
    have hp : (0:ℚ)<3*x-6 := sub_pos.mpr (by exact_mod_cast (by omega : 6<3*x))
    exact div_nonneg (by positivity) hp.le

end FirstStops.High
end

-- HighExit
section
namespace FirstStops.High

theorem paid {j d x y t r : ℕ} (hb : 6<3*x) (ht : 0<t) (hr : r≤6*t)
    (hd : d≤j) (h : flow (6*t-r) t j x * 2^d ≤ (t*2^j)*incPart 6 d y) :
    fee 6 j x d y ≤ payment t r x := by
  have v : t*lost 6 j x d y ≤ r*3^(odds j x) := by
    have e : flow (6*t-r) t j x + r*3^(odds j x) = t*incPart 6 j x := by
      unfold flow incPart
      rw [Nat.add_right_comm,Nat.mul_comm r,← Nat.mul_add,Nat.sub_add_cancel hr]
      ring
    have g : flow (6*t-r) t j x ≤ t*(2^(j-d)*incPart 6 d y) := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<(2:ℕ)^d)
      apply h.trans
      rw [show (2:ℕ)^j=2^(j-d)*2^d by rw [← Nat.pow_add,Nat.sub_add_cancel hd]]
      exact le_of_eq (by ac_rfl)
    unfold lost
    rw [Nat.mul_sub]
    omega
  have p : (0:ℚ)<3*x-6 := sub_pos.mpr (by exact_mod_cast hb)
  have l : (0:ℚ)<(t:ℚ) := by positivity
  have u : (t:ℚ)*lost 6 j x d y ≤ (r:ℚ)*3^(odds j x) := by exact_mod_cast v
  rw [fee,payment,divPart,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hb.le,Nat.cast_mul]
  push_cast
  field_simp
  linarith only [u]

theorem active {m x t r : ℕ} (h : stuck t r x) (hm : 32≤m)
    (hx : 3*2^m ≤ x) (hu : x % 3≠0) (ht : 0<t) (hr : r≤6*t) :
    Reach 0 (m+19) (6*t-r) t x := by
  have a := boundary h hm hx hu 0 (by omega)
  have b : 786432≤x := a.2.2
  refine ⟨hu,ht,?_⟩
  intro j hj d hd hdj y hy he
  have z := (boundary h hm hx hu j hj).2.2
  by_contra! e
  exact h ⟨j,d,y,by omega,⟨safe_reverse hd (he.symm ▸ z),hy⟩,by omega,he,
    paid (by omega) ht hr (by omega) e⟩

theorem limit {m x t : ℕ} (hm : 32≤m)
    (hx : 3*2^m ≤ x) (hu : x % 3≠0) (ht : 0<t) :
    hasExit (unitAbove 1024) 6 x (payment t (3*t)) := by
  by_contra h
  have p := (active (t:=t) (r:=3*t) h hm hx hu ht (by omega)).take
    (i:=1) (k:=0) (by omega) (m:=1) (by omega)
  have v := p.current (by decide)
  have u : bit x=0 ∨ bit x=1 := by unfold bit;omega
  rcases u with u|u <;>
    simp [flow,odds,offset,u] at v <;> omega

end FirstStops.High
end

-- HighWeight
section
namespace FirstStops.High
open Finset

def weigh (h : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ i ∈ range n, (g i:ℚ)/((h:ℚ)+i)

def cost (l : ℕ) (g : ℕ → ℕ) := weigh (2^l) g (2^l)

theorem span_cast (g : ℕ → ℕ) (a n : ℕ) :
    (span g a n:ℚ) = ∑ i ∈ range n, (g (a+i):ℚ) := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span,sum_range_succ,Nat.cast_add,ih]

theorem weigh_increasing {f g : ℕ → ℕ} (h n : ℕ) (hfg : ∀ i, f i≤g i) :
    weigh h f n≤weigh h g n := by
  exact sum_le_sum (fun i _ =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hfg i)) (by positivity))

theorem upfront {x d : ℕ} (hd : 0<d) :
    (x:ℚ)/d ≤ (ceiling (4294967296*x) d:ℚ)/4294967296 := by
  have p : (4294967296:ℚ)*x ≤ (ceiling (4294967296*x) d:ℚ)*d := by
    exact_mod_cast paid_up hd (4294967296*x)
  exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by rwa [mul_comm])

theorem strip_bound {s : ℕ} (hs : 0<s) (g : ℕ → ℕ) (j : ℕ) :
    weigh (64*s) g (s*(j+1)) ≤ weigh (64*s) g (s*j) +
      ((span g 0 (s*(j+1)):ℚ)-span g 0 (s*j)) / ((s:ℚ)*(64+j)) := by
  have h (i : ℕ) : (g (s*j+i):ℚ) / (↑(64*s:ℕ)+↑(s*j+i)) ≤
      (g (s*j+i):ℚ)/((s:ℚ)*(64+j)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith only [show (0:ℚ)≤i by positivity]
  rw [Nat.mul_succ,span_add,Nat.cast_add,Nat.zero_add,add_sub_cancel_left,span_cast,
    weigh,weigh,sum_range_add,Finset.sum_div]
  exact add_le_add le_rfl (sum_le_sum (fun i _ => h i))

theorem cost_split (g : ℕ → ℕ) (l : ℕ) :
    cost (l+1) g ≤ (cost l (fun i => g (2*i))+cost l (fun i => g (2*i+1)))/2 := by
  unfold cost weigh
  rw [Nat.pow_succ',binarySum,add_div,Finset.sum_div,Finset.sum_div]
  apply add_le_add
  · refine sum_le_sum (fun i _ => le_of_eq ?_)
    push_cast
    rw [div_div]
    ring
  · refine sum_le_sum (fun i _ => ?_)
    rw [div_div]
    push_cast
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith

theorem harmonic_ok {h : ℕ} (hh : 0<h) (n : ℕ) :
    weigh h (fun _ => 1) n≤ (harmonic h n:ℚ)/4294967296 := by
  induction n with
  | zero => simp [weigh,harmonic]
  | succ n ih =>
    unfold weigh at *
    rw [sum_range_succ,harmonic,Nat.cast_add,add_div]
    exact add_le_add ih (by rw [← Nat.cast_add]; exact upfront (by omega))

theorem full_price (l : ℕ) :
    cost l (fun _ => 1) ≤ (fullPrice l:ℚ)/65536 := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases h : l<8
    · have a := allAt_ok harmonic_test l h
      simp only [Nat.ble_eq] at a
      have b : (harmonic (2^l) (2^l):ℚ) ≤ 65536*(fullPrice l:ℚ) := by exact_mod_cast a
      exact (harmonic_ok (h:=2^l) (by positivity) _).trans (by linarith only [b])
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8≤l)
    rw [show 8+i=7+i+1 by omega]
    have e : fullPrice (7+i+1)=fullPrice (7+i) := by
      rw [Nat.add_comm 7 i]
      rfl
    rw [e]
    exact (cost_split _ _).trans (by
      have q := ih (7+i) (by omega)
      linarith only [q])

theorem cost_bound {g : ℕ → ℕ} (one : ∀ i, g i≤1) (l : ℕ) :
    cost l g ≤ (fullPrice l:ℚ)/65536 :=
  (weigh_increasing _ _ one).trans (full_price l)

end FirstStops.High
end

-- HighStrips
section
namespace FirstStops.High

theorem corrected_strip {g : ℕ → ℕ} {s j : ℕ} (hs : 0<s) {r : ℚ}
    (h : weigh (64*s) g (s*j) ≤ r+(span g 0 (s*j):ℚ)/((s:ℚ)*(64+j))) :
    weigh (64*s) g (s*(j+1)) ≤ r+(span g 0 (s*(j+1)):ℚ)/((s:ℚ)*(64+j)) := by
  apply (strip_bound hs g j).trans
  rw [sub_div]
  linarith only [h]

theorem strip_update {s j k y : ℕ} (hs : 0<s) (hy : y≤k) :
    (y:ℚ)/((s:ℚ)*(64+j)) ≤
    (ceiling (4294967296*k) (s*(64+j)*(65+j)):ℚ)/4294967296 +
    (y:ℚ)/((s:ℚ)*(64+↑(j+1:ℕ))) := by
  have e : (y:ℚ)/((s:ℚ)*(64+j)) =
      (y:ℚ)/(↑(s*(64+j)*(65+j):ℕ)) + (y:ℚ)/((s:ℚ)*(64+↑(j+1:ℕ))) := by
    push_cast
    rw [show (64:ℚ)+(j+1)=65+j by ring]
    field_simp
    ring
  rw [e]
  exact add_le_add ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hy)
    (by positivity)).trans (upfront (by positivity))) le_rfl

theorem strip_sum {g : ℕ → ℕ} {b s : ℕ} (hs : 0<s)
    (cnt : ∀ n, span g 0 n≤chunks b 9 n) (j lim : ℕ)
    (h : span g 0 (s*j)≤lim) :
    weigh (64*s) g (s*j) ≤ (wages b s j lim:ℚ)/4294967296 +
      (span g 0 (s*j):ℚ)/((s:ℚ)*(64+j)) := by
  induction j generalizing lim with
  | zero => simp [weigh,wages,span]
  | succ j ih =>
    let k := min lim (chunks b 9 (s*(j+1)))
    have a : span g 0 (s*(j+1))≤k := le_min h (cnt _)
    have c := ih k ((span_mono (by rw [Nat.mul_succ];omega : s*j≤s*(j+1))).trans a)
    apply (corrected_strip hs c).trans
    rw [wages,Nat.cast_add,add_div,add_assoc]
    exact add_le_add le_rfl (strip_update hs a)

theorem counted {g : ℕ → ℕ} {b s : ℕ} (hs : 0<s)
    (cnt : ∀ n, span g 0 n≤chunks b 9 n) :
    weigh (64*s) g (64*s) ≤ (stripPrice b s:ℚ)/65536 := by
  let k := chunks b 9 (s*64)
  have q := cnt (s*64)
  have e := corrected_strip hs (strip_sum hs cnt 63 k
    ((span_mono (by omega : s*63 ≤ s*64)).trans q))
  have z : (span g 0 (s*64):ℚ)/((s:ℚ)*(64+↑(63:ℕ))) ≤
      (ceiling (4294967296*k) (s*127):ℚ)/4294967296 := by
    rw [show (s:ℚ)*(64+↑(63:ℕ))=↑(s*127:ℕ) by push_cast;ring]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr q) (by positivity)).trans (upfront
      (by positivity))
  have hp := paid_up (by decide : 0<65536) (wages b s 63 k+ceiling (4294967296*k) (s*127))
  change _≤stripPrice b s * 65536 at hp
  have r : (wages b s 63 k:ℚ)+(ceiling (4294967296*k) (s*127):ℚ) ≤
      (stripPrice b s:ℚ)*65536 := by exact_mod_cast hp
  rw [Nat.mul_comm 64 s] at *
  linarith only [e,z,r]

theorem Caps.price {u V b : ℕ} (h : Caps u V b) (z : ℕ)
    {g : ℕ → ℕ} (one : ∀ i, g i≤1)
    (p : ∀ i, g i=1 → Reach 16 26 V 128 (z+3^u*i))
    {l : ℕ} (hl : 6≤l) :
    cost l g ≤ (stripPrice b (2^(l-6)):ℚ)/65536 := by
  have q := h z g one p
  have e : 2^l=64*2^(l-6) := by
    rw [show 64=2^6 by decide,← Nat.pow_add,Nat.add_sub_of_le hl]
  rw [cost,e]
  exact counted (by positivity) (fun n => chunks_ok one q 9 (by decide) 0 n)

end FirstStops.High
end

-- HighQuoteWeight
section
namespace FirstStops.High
open Finset

namespace Run
variable {g : Grid} {u z l i : ℕ} {f : ℕ → ℕ}

theorem zero_cost (r : Run g u z l 0 f) (h : g.Valid) : cost l f=0 := by
  simp [cost,weigh,r.zero h]

theorem quote (r : Run g u z l i f) (h : g.Valid) {j e : ℕ}
    (q : Quote g u j e) (hi : i≤j) (hl : l≤16) :
    cost l f≤(tagPrice l e:ℚ)/65536 := by
  unfold tagPrice
  split
  · exact cost_bound r.one l
  rename_i hc
  obtain ⟨hj,V,b,c,hV,p⟩ := q
  have a : g.level i≤V*512 := (g.increase h hi hj).trans hV
  have good (x : ℕ) (hx : f x=1) : Reach 16 26 V 128 (z+3^u*x) := by
    have v := (r.live x hx).enlarge (c:=V) (d:=128) (by decide) (by omega)
    exact ⟨v.unit,v.pos,fun d he => v.guard d (by omega)⟩
  have e' := allAt_ok p (l-7) (by omega)
  simp only [Nat.ble_eq,show l-7+1=l-6 by omega] at e'
  exact (c.price z r.one good (by omega : 6≤l)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr e') (by norm_num))

theorem list (r : Run g u z l i f) (h : g.Valid) (hl : l≤16)
    {b : Bands} (v : ValidList g u b) :
    cost l f≤(pick i (fullPrice l) (priceBands l b):ℚ)/65536 := by
  induction b with
  | nil => exact cost_bound r.one l
  | cons p b ih =>
    obtain ⟨j,e⟩ := p
    rw [priceBands,pick]
    split
    · rename_i hi
      exact r.quote h (v (j,e) (by simp)) hi hl
    · exact ih (fun t ht => v _ (List.mem_cons_of_mem _ ht))

theorem ask_cost {m : Books} (r : Run g u z l i f) (h : g.Valid)
    (v : ValidBooks g m) (hl : l≤16) :
    cost l f≤(ask g m (min u g.cap) l i:ℚ)/65536 := by
  have e := cost_bound r.one l
  unfold ask menu
  by_cases a : u<g.cap
  · rw [min_eq_left a.le,ite_eq_left a]
    rcases min_choice (fullPrice l) (pick i (fullPrice l) (priceBands l (m u))) with t|t
    · rw [t];exact e
    · rw [t];exact r.list h hl (v u a)
  · rw [min_eq_right (by omega : g.cap≤u),ite_eq_right (by omega),pick,min_self]
    exact e

theorem split_cost (z : ℕ) :
    cost (l+1) f≤(cost l (subrow f z 0)+cost l (subrow f z 1))/2 := by
  have hb : bit z=0 ∨ bit z=1 := by unfold bit;omega
  change _ ≤ (cost l (fun i => f (2*i + skip z 0)) + cost l (fun i => f (2*i+skip z 1)))/2
  rcases hb with e|e
  · simpa [skip,e] using cost_split f l
  · simpa [skip,e,add_comm] using cost_split f l

end Run

theorem min_next (g : Grid) (u : ℕ) : g.next (min u g.cap) = min (u+1) g.cap := by
  unfold Grid.next
  omega

namespace Ledger
variable {g : Grid} {m : Books} {t : Ledger g m}

theorem horizon (h : t.Valid) {l : ℕ} (hl : l≤16) {u z i : ℕ} {f : ℕ → ℕ}
    (r : Run g u z l i f) :
    cost l f≤(t.J (min u g.cap) (z % 9) l i:ℚ)/65536 := by
  induction l generalizing u z i f with
  | zero =>
    by_cases a : i=0
    · subst i;rw [r.zero_cost h.grid]; positivity
    have e := h.init _ _ _ (min_le_right u g.cap) (to_tag r.tag) (by omega : 0<i)
    exact (cost_bound r.one 0).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr e) (by norm_num))
  | succ l ih =>
    by_cases a : i=0
    · subst i;rw [r.zero_cost h.grid]; positivity
    rcases h.step _ _ _ _ (min_le_right u g.cap) (to_tag r.tag) hl (by omega : 0<i)
      with s|s
    · exact (r.ask_cost h.grid h.books hl).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr s) (by norm_num))
    · have b := ih (by omega) (r.left h.grid (by omega))
      have c := ih (by omega) (r.right h.grid (by omega))
      rw [child_left r.wide] at b
      rw [child_right r.wide,← min_next] at c
      have d : (t.evenJ (min u g.cap) (z % 9) l i:ℚ) + t.oddJ (min u g.cap) (z % 9) l i ≤
          2*(t.J (min u g.cap) (z % 9) (l+1) i:ℚ) := by exact_mod_cast s
      unfold evenJ oddJ at d
      exact (Run.split_cost z).trans (by linarith only [b,c,d])

end Ledger
end FirstStops.High
end

-- HighStack
section
namespace FirstStops.High
open Finset

def layers (n : ℕ) (F : ℕ → ℕ → ℕ) :=
  ∑ j ∈ range n, cost (16+j) (F j)

def splitRows (F : ℕ → ℕ → ℕ) (Z : ℕ → ℕ) (b j : ℕ) :=
  subrow (F (j+1)) (Z (j+1)) b

theorem layers_split (n : ℕ) (F : ℕ → ℕ → ℕ) (Z : ℕ → ℕ) :
    layers (n+1) F≤cost 16 (F 0) +
      (layers n (splitRows F Z 0)+layers n (splitRows F Z 1))/2 := by
  rw [layers,sum_range_succ',Nat.add_zero,add_comm _ (cost 16 (F 0)),layers,layers,
    ← sum_add_distrib,Finset.sum_div]
  apply add_le_add le_rfl
  exact sum_le_sum (fun j _ => Run.split_cost (Z (j+1)))

namespace Ledger
variable {g : Grid} {m : Books} {t : Ledger g m}

theorem stack (v : t.Valid) (n : ℕ) (Z : ℕ → ℕ) {u i s : ℕ} (F : ℕ → ℕ → ℕ)
    (hu0 : 11≤min u g.cap) (same : ∀ j, Z j % 9=s)
    (h : ∀ j, Run g u (Z j) (16+j) i (F j)) :
    layers n F ≤ (t.P (min u g.cap) s i:ℚ)/65536 := by
  induction n generalizing Z u i s F with
  | zero =>
    rw [layers,range_zero,sum_empty]
    positivity
  | succ n ih =>
    by_cases hi : i=0
    · subst i
      have q : layers (n+1) F=0 := sum_eq_zero (fun j _ => (h j).zero_cost v.grid)
      rw [q];positivity
    have hi' : 0<i := by omega
    have hu := (h 0).wide
    have hs : Tag s := by rw [← same 0]; exact to_tag (h 0).tag
    have a := horizon v (by decide : 16+0≤16) (h 0)
    rw [same 0,Nat.add_zero] at a
    have b := ih (fun j => child (Z (j+1)) u 0) (u:=u) (i:=g.down s i)
      (s:=evenTag s) (splitRows F Z 0) hu0
      (fun j => by rw [child_left hu,same]) (fun j => by
        have q := (h (j+1)).left v.grid hi'
        rw [same] at q
        exact q)
    have c := ih (fun j => child (Z (j+1)) u 1) (u:=u+1) (i:=g.up i)
      (s:=oddTag s) (splitRows F Z 1) (by omega)
      (fun j => by rw [child_right hu,same]) (fun j => (h (j+1)).right v.grid hi')
    rw [← min_next] at c
    have d : 2*(t.J (min u g.cap) s 16 i:ℚ) +
        t.evenP (min u g.cap) s i + t.oddP (min u g.cap) s i ≤
        2*(t.P (min u g.cap) s i:ℚ) := by exact_mod_cast v.drift _ _ _ hu0 (min_le_right u g.cap) hs hi'
    unfold evenP oddP at d
    exact (layers_split n F Z).trans (by linarith only [a,b,c,d])

end Ledger
end FirstStops.High
end

-- HighCash
section
namespace FirstStops.High
open Finset

abbrev Big (x : ℕ) := 12884901888≤x ∧ x % 3≠0

def Chosen (x w : ℕ) :=
  w≤3*multiplier x ∧ hasExit (unitAbove 1024) 6 x (payment (multiplier x) w) ∧
  ∀ p, p<w → stuck (multiplier x) p x

theorem exists_chosen {x : ℕ} (h : Big x) : ∃ w, Chosen x w :=
  first (p:=fun n => hasExit (unitAbove 1024) 6 x (payment (multiplier x) n))
    (limit (m:=32) (by decide) h.1 h.2 (positive x))

noncomputable def charged (x : ℕ) : ℕ := by
  classical
  exact if h : Big x then Classical.choose (exists_chosen h) else 0

theorem charged_ok {x : ℕ} (h : Big x) : Chosen x (charged x) := by
  classical
  rw [charged,dite_eq_left h]
  exact Classical.choose_spec (exists_chosen h)

noncomputable def cash (x : ℕ) : ℚ := payment (multiplier x) (charged x) x

theorem cash_zero {x : ℕ} (h : charged x=0) : cash x=0 := by
  rw [cash,payment,h,Nat.cast_zero,zero_div,zero_div]

theorem idle {x : ℕ} (h : ¬Big x) : cash x=0 := by
  apply cash_zero
  classical
  rw [charged,dite_eq_right h]

theorem cash_pos (x : ℕ) : 0≤cash x := by
  by_cases h : Big x
  · have d : (0:ℚ)<3*x-6 := sub_pos.mpr (by exact_mod_cast (by have := h.1;omega : 6<3*x))
    exact div_nonneg (by positivity) d.le
  · rw [idle h]

theorem cash_exit {x : ℕ} (h : Big x) : hasExit (unitAbove 1024) 6 x cash :=
  by
    have e := (charged_ok h).2.1
    unfold hasExit at e ⊢
    unfold cash
    exact e

theorem collect {x p m : ℕ} (hm : 32≤m) (hx : 3*2^m≤x) (hp : p<charged x) :
    tick x p (m+19) ∧ charged x≤3*multiplier x := by
  have b : Big x := by
    by_contra e
    rw [charged,dite_eq_right e] at hp
    omega
  obtain ⟨hi,_,ns⟩ := charged_ok b
  exact ⟨active (ns p hp) hm hx b.2 (positive x) (by omega),hi⟩

noncomputable def paidSlot (p x : ℕ) := if p<charged x then 1 else 0

theorem slot_cap (p x : ℕ) : paidSlot p x≤1 := by
  unfold paidSlot
  split <;> omega

theorem slot_true {p x : ℕ} (h : paidSlot p x=1) : p<charged x := by
  simpa [paidSlot] using h

theorem slot_count (x : ℕ) {w : ℕ} (h : charged x≤w) :
    ∑ p ∈ range w, (paidSlot p x:ℚ)=charged x := by
  induction w,h using Nat.le_induction with
  | base =>
    have e : ∀ p ∈ range (charged x), (paidSlot p x:ℚ)=1 :=
      fun p hp => by rw [paidSlot,ite_eq_left (mem_range.mp hp),Nat.cast_one]
    rw [sum_congr rfl e]
    simp
  | succ i hi ih =>
    rw [sum_range_succ,ih,paidSlot,ite_eq_right (by omega),Nat.cast_zero,add_zero]

end FirstStops.High
end

-- HighBoxes
section
namespace FirstStops.High
open Finset

def slotN (j k : ℕ) := 2^(32+j-k)
def address (k r j i : ℕ) := r+2^k*(3*(slotN j k+i))

theorem address_low {k : ℕ} (hk : k≤16) (r j i : ℕ) :
    3*2^(32+j) ≤ address k r j i := by
  have e : 3*2^(32+j)=2^k*(3*slotN j k) := by
    rw [slotN,← Nat.mul_left_comm (3:ℕ) (2^k),← Nat.pow_add,
      Nat.add_sub_of_le (by omega : k≤32+j)]
  rw [e,address,Nat.mul_add 3,Nat.mul_add (2^k)]
  omega

theorem slot16 (j : ℕ) : slotN j 16=2^(16+j) := by
  rw [slotN,show 32+j-16=16+j by omega]

theorem address_16 (r j i : ℕ) :
    address 16 r j i=r+2^16*(3*(2^(16+j)+i)) := by rw [address,slot16]

theorem same_scale (r j i : ℕ) : multiplier (address 16 r j i) = multiplier r :=
  shift_multiplier _ _

theorem valid_tick {k r j i p : ℕ} (hk : k≤16) (h : p<charged (address k r j i)) :
    tick (address k r j i) p (32+j+19) ∧ charged (address k r j i)≤3*multiplier (address k r j i) :=
  collect (by omega) (address_low hk _ _ _) h

theorem no_cash {k r d s : ℕ} (hk : k≤16) (e : endCode k r d s=true)
    (j i : ℕ) : cash (address k r j i)=0 := by
  apply cash_zero
  by_contra h
  have v := (valid_tick (p:=0) hk (by omega : 0<charged (address k r j i))).1
  exact dead hk (by omega : 16≤32+j+19) e v (Nat.zero_le _)

def place (r j : ℕ) := path 16 r+3^(countOdd r)*2^(16+j)

theorem same_place {r : ℕ} (h : 11≤countOdd r) (j : ℕ) : place r j % 9=label r := by
  rw [place,step_tag (by omega),label]

noncomputable def slots (r a j i : ℕ) := paidSlot a (address 16 r j i)

namespace Receipt
variable {g : Grid} {m : Books} {t : Ledger g m} {r d y b j : ℕ}

theorem forward (h : Receipt t r j d y b) {k i a : ℕ}
    (p : a<charged (address 16 r k i)) :
    a<limitWidth r j d y ∧
    Reach 16 (16+k+19) (height r-a) 65536 (place r k+3^(countOdd r)*i) := by
  obtain ⟨ht,hp⟩ := valid_tick (by decide) p
  rw [same_scale] at hp
  rw [address_16] at ht
  have q := entry (by omega : 16≤32+k+19) ht (by omega) h.window
  rw [show 32+k+19-16=16+k+19 by omega,Nat.mul_add (3^_) _ i,← Nat.add_assoc] at q
  exact q

theorem upper_count (h : Receipt t r j d y b) (k i : ℕ) :
    charged (address 16 r k i)≤limitWidth r j d y := by
  by_contra! e
  exact Nat.lt_irrefl _ (h.forward e).1

theorem batch (h : Receipt t r j d y b) (a k : ℕ) :
    Run g (countOdd r) (place r k) (16+k) (g.index (height r-a)) (slots r a k) := by
  have hu := h.floor
  have hs := same_place hu k
  have unit : Tag (label r) := to_tag (mod_path (Nat.ne_of_gt h.unit) 16)
  unfold Tag at unit
  refine ⟨by omega,by omega,fun i => slot_cap a _,?_⟩
  intro i hi
  have q := (h.forward (slot_true hi)).2
  have a' := (g.index_ok (Nat.le_trans (Nat.sub_le (height r) a) h.top)).2.1
  exact q.enlarge (by decide) (Nat.mul_le_mul_right _ a')

end Receipt
end FirstStops.High
end

-- HighScale
section
namespace FirstStops.High
open Finset

def norm : ℚ := 1663958329797047418

theorem positive_norm : 0<norm := by norm_num [norm]

theorem weight_fact {x n : ℕ} (h : 65536≤n) (b : 196608*n≤x) :
    (38654705658:ℚ)*n≤65536*(3*x-6:ℚ) := by
  have e : 38654705658*n + 65536*6 ≤ 65536*(3*x) := by omega
  have y : (38654705658:ℚ)*n + 65536*6 ≤ 65536*(3*x) := by exact_mod_cast e
  linarith only [y]

theorem one_address {x n u r : ℕ} (h : 65536≤n) (b : 196608*n≤x) (hu : u≤16) :
    norm * payment (3^u) r x ≤
       (3^(16-u):ℚ)*65536*((r:ℚ)/n) := by
  have hn : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
  have hx : (0:ℚ)<3*x-6 := sub_pos.mpr (by exact_mod_cast (by omega : 6<3*x))
  have e : norm=(3:ℚ)^(16-u)*3^u*38654705658 := by
    rw [← pow_add,Nat.sub_add_cancel hu]
    norm_num [norm]
  rw [e,payment,Nat.cast_pow,Nat.cast_ofNat]
  have w := weight_fact h b
  have t := mul_le_mul_of_nonneg_left w
    (show (0:ℚ)≤r by positivity)
  field_simp
  linarith only [t,w]

noncomputable def box (k r j : ℕ) :=
  ∑ i ∈ range (slotN j k), norm * cash (address k r j i)

def Budget (k r A : ℕ) := ∀ n : ℕ, (∑ j ∈ range n, box k r j)≤(A:ℚ)

namespace Receipt
variable {g : Grid} {m : Books} {t : Ledger g m} {r d y b j : ℕ}

theorem single (h : Receipt t r j d y b) (k i : ℕ) :
    norm * cash (address 16 r k i) ≤
      (3^(16-odds 16 r):ℚ)*65536 *
        ∑ a ∈ range (limitWidth r j d y),
          (slots r a k i:ℚ)/(↑(2^(16+k):ℕ)+i) := by
  have hu : odds 16 r≤16 := by have := h.ceil;unfold countOdd at this;omega
  have hi : 65536≤2^(16+k)+i := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤16+k)) (Nat.le_add_right _ _)
  have ax : 196608*(2^(16+k)+i) ≤ address 16 r k i := by
    rw [address_16]
    omega
  unfold slots
  rw [← sum_div,slot_count _ (h.upper_count k i),← Nat.cast_add,cash,same_scale]
  exact one_address hi ax hu

theorem column (h : Receipt t r j d y b) (k : ℕ) :
    box 16 r k ≤
      (3^(16-odds 16 r):ℚ)*65536 *
        ∑ a ∈ range (limitWidth r j d y), FirstStops.High.cost (16+k) (slots r a k) := by
  rw [box,slot16]
  apply (sum_le_sum (s:=range (2^(16+k))) (fun i _ => h.single k i)).trans
  rw [← mul_sum,sum_comm]
  exact le_rfl

theorem total (h : Receipt t r j d y b) (v : t.Valid) (hc : 17≤g.cap) :
    Budget 16 r b := by
  intro n
  apply (sum_le_sum (s:=range n) (fun k _ => h.column k)).trans
  rw [← mul_sum,sum_comm]
  have w (a : ℕ) : layers n (slots r a) ≤
      (t.P (countOdd r) (label r) (g.index (height r-a)):ℚ)/65536 := by
    have f := h.floor
    have e := h.ceil
    have p := Ledger.stack v n (place r) (slots r a) (by omega) (same_place f) (h.batch a)
    rwa [min_eq_left (by omega : countOdd r≤g.cap)] at p
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => w a))
    (show (0:ℚ)≤(3^(16-odds 16 r):ℚ)*65536 by positivity)).trans
  have q := congrArg (fun x : ℕ => (x:ℚ)) h.cost
  simp only [Nat.cast_mul,span_cast,Nat.zero_add,Nat.cast_pow,Nat.cast_ofNat] at q
  rw [← sum_div,← q]
  exact le_of_eq (by ring)

end Receipt
end FirstStops.High
end

-- HighBudget
section
namespace FirstStops.High
open Finset
open FirstStops.High.Vector

theorem slotDoubled {k : ℕ} (hk : k<16) (j : ℕ) : slotN j k=2*slotN j (k+1) := by
  rw [slotN,slotN,show 32+j-k=32+j-(k+1)+1 by omega,Nat.pow_succ']

theorem box_double {k : ℕ} (hk : k<16) (j r : ℕ) :
    box k r j=box (k+1) r j+box (k+1) (r+3*2^k) j := by
  have even (i : ℕ) : address k r j (2*i)=address (k+1) r j i := by
    rw [address,address,slotDoubled hk,Nat.pow_succ]
    ring
  have odd (i : ℕ) : address k r j (2*i+1)=address (k+1) (r+3*2^k) j i := by
    rw [address,address,slotDoubled hk,Nat.pow_succ]
    ring
  rw [box,box,box,slotDoubled hk,binarySum]
  simp only [even,odd]

theorem box_pair {k r a b : ℕ} (hk : k<16)
    (h : Budget (k+1) r a) (v : Budget (k+1) (r+3*2^k) b) :
    Budget k r (a+b) := by
  intro n
  simp only [box_double hk,sum_add_distrib,Nat.cast_add]
  exact add_le_add (h n) (v n)

theorem box_dead {k r a b : ℕ} (hk : k≤16) (e : endCode k r a b=true) :
    Budget k r 0 := by
  intro n
  have q (j : ℕ) : box k r j=0 :=
    sum_eq_zero (fun i _ => by rw [no_cash hk e,mul_zero])
  simp [q]

theorem plan_ok {g : Grid} {m : Books} {p tab : Board}
    (v : (ledger g m p).Valid) (hi : 17≤g.cap) (t : ready g p tab)
    {a : Plan} {k r : ℕ} (hk : k≤16) (h : a.test g k r=true) :
    Budget k r (a.tally g p tab k r) := by
  induction a generalizing k r with
  | stop d y => exact box_dead hk h
  | live j d y u l =>
    rw [Plan.test,Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨rfl,hs⟩ := h
    exact (receipt m v.grid t hs).total v hi
  | pair x y a b =>
    simp only [Plan.test,Bool.and_eq_true,Nat.blt_eq] at h
    exact box_pair h.1.1 (a h.1.1 h.1.2) (b h.1.1 h.2)

end FirstStops.High
end

-- HighAll
section
namespace FirstStops.High
open Finset

def top (j : ℕ) := 3*2^(32+j)

theorem third_sum (f : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (3*n), f i = (∑ i ∈ range n, f (3*i)) +
      (∑ i ∈ range n, f (3*i+1)) + ∑ i ∈ range n, f (3*i+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,
      sum_range_succ,sum_range_succ,sum_range_succ]
    ring

theorem from_zero (j : ℕ) :
    (∑ i ∈ range (top j), norm*cash (top j+i))=box 0 1 j + box 0 2 j := by
  have z (i : ℕ) : cash (top j+3*i)=0 := by
    apply idle
    unfold Big top
    omega
  have one (i : ℕ) : top j+(3*i+1)=address 0 1 j i := by
    simp only [address,top,slotN,Nat.sub_zero,Nat.pow_zero]
    omega
  have two (i : ℕ) : top j+(3*i+2)=address 0 2 j i := by
    simp only [address,top,slotN,Nat.sub_zero,Nat.pow_zero]
    omega
  rw [show top j=3*slotN j 0 by rfl,third_sum,box,box]
  simp only [← show top j=3*slotN j 0 by rfl,z,mul_zero,sum_const_zero,zero_add,one,two]

theorem summing (n : ℕ) :
    (∑ x ∈ range (top n), norm*cash x)=
    (∑ j ∈ range n, box 0 1 j)+(∑ j ∈ range n, box 0 2 j) := by
  induction n with
  | zero =>
    rw [range_zero,sum_empty,sum_empty,add_zero]
    apply sum_eq_zero
    intro i hi
    have h : i<12884901888 := mem_range.mp hi
    rw [idle (by unfold Big;omega),mul_zero]
  | succ n ih =>
    have e : top (n+1)=top n+top n := by
      rw [top,top,← Nat.add_assoc,Nat.pow_succ]
      omega
    rw [e,sum_range_add,ih,from_zero,sum_range_succ,sum_range_succ]
    ring

theorem contains (s : Finset ℕ) : ∃ n, s⊆range (top n) := by
  refine ⟨∑ j ∈ s, j,?_⟩
  intro i hi
  have h : i≤∑ j ∈ s,j := single_le_sum (f:=fun x => x) (fun _ _ => Nat.zero_le _) hi
  apply mem_range.mpr
  unfold top
  have k := Nat.lt_two_pow_self (n:=32+∑ j ∈ s,j)
  omega

theorem total_cash {a b : ℕ} (x : Budget 0 1 a) (y : Budget 0 2 b) :
    smallTotal (fun i => unitAbove 1024 i ∧ 12884901888≤i) cash ((↑(a+b:ℕ):ℚ)/norm) := by
  intro s _
  obtain ⟨n,hn⟩ := contains s
  have e : ∑ i ∈ s, norm*cash i ≤ ∑ i ∈ range (top n), norm*cash i :=
    sum_le_sum_of_subset_of_nonneg hn
      (fun i _ _ => mul_nonneg positive_norm.le (cash_pos i))
  rw [← mul_sum,summing] at e
  rw [le_div_iff₀ positive_norm,mul_comm,Nat.cast_add]
  exact e.trans (add_le_add (x n) (y n))

end FirstStops.High
end

-- FeeEnter
section
namespace FirstStops

/-- First entry into a lower band costs at most one unit of shifted
intercept per shortcut step. -/
theorem enter_cost {c J i x : ℕ} (hx : c≤3*x) (hi : i≤J)
    (hp : 0<path i x) (h : ∀ j, j≤i → path i x ≤ path j x) :
    2^i*(3*path i x-(c+J)) ≤ divPart c i x := by
  have q : path i x ≤ x := h _ (Nat.zero_le _)
  have o := slope_bound (by omega : 0<x) q
  have cost := record_cost hp h
  have b := parts hx i
  have u := Nat.mul_le_mul_right c o
  have v := Nat.mul_le_mul_right (2^i) hi
  unfold incPart at b
  rw [Nat.mul_sub,Nat.mul_add,Nat.mul_comm (2^i) J]
  omega

theorem enter_transfer {c J i x h p q : ℕ} (hx : c≤3*x) (hi : i≤J)
    (hp : 0<path i x) (hmin : ∀ j, j≤i → path i x ≤ path j x)
    (hb : shifted (c+J) p q (path i x) h) :
    shifted c p q x (i+h) := by
  have e : divPart c (i+h) x = 3^(odds h (path i x))*divPart c i x := by
    unfold divPart
    rw [odds_add,Nat.pow_add,Nat.mul_comm (3^odds i x),Nat.mul_assoc]
  unfold shifted at *
  rw [e,Nat.pow_add]
  calc
    _ = 2^i*(3*q*2^h) := by ac_rfl
    _ ≤ 2^i*(p*divPart (c+J) h (path i x)) := Nat.mul_le_mul_left _ hb
    _ = p*(3^(odds h (path i x))*(2^i*(3*path i x-(c+J)))) := by unfold divPart;ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (enter_cost hx hi hp hmin))

theorem enter_from {c J x h p q A : ℕ} (hx : c≤3*x) (hl : 2*A ≤ x)
    (ha : 2<A) (p₀ : finish x h) (hit : ∃ j, j≤J ∧ path j x < 2*A)
    (low : ∀ y t, A≤y → y<2*A → finish y t → shifted (c+J) p q y t) :
    shifted c p q x h := by
  obtain ⟨j,hj,hy⟩ := hit
  obtain ⟨i,hi,good,early⟩ := first (p:=fun z => path z x < 2*A) hy
  have ip : 0<i := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,path] at good
    omega
  obtain ⟨s,hs,lim⟩ := last_step (x:=x) ip
  have ample : A≤path i x := by have e := early s hs;omega
  have minimal (t : ℕ) (ht : t≤i) : path i x ≤ path t x := by
    by_cases e : t=i
    · rw [e]
    have a := early t (by omega)
    omega
  obtain ⟨k,rfl,hf⟩ := finish_drop p₀ (by omega : 2<path i x)
  exact enter_transfer hx (hi.trans hj) (by omega) minimal (low _ _ ample good hf)

theorem shifted_to_q {x h c p q a b : ℕ} (hx : c<3*x) (hq : 0<q) (hb : 0<b)
    (w : shifted c p q x h) (le : p*b ≤ a*q) : ratioQ c x h ≤ (a:ℚ)/b := by
  have e : (3:ℚ)*q*2^h ≤ p*(divPart c h x:ℚ) := by exact_mod_cast w
  have t : (p:ℚ)*b ≤ a*(q:ℚ) := by exact_mod_cast le
  have q₀ : (0:ℚ)<q := by positivity
  have b₀ : (0:ℚ)<b := by positivity
  have d := pos_part hx h
  apply le_trans (b:=(p:ℚ)/q)
  · unfold ratioQ
    field_simp
    linarith only [e]
  field_simp
  linarith only [t]

end FirstStops
end

-- FeePad
section
namespace FirstStops

/-- A product of nonnegative increments with sum t<2 costs at most
(2+t)/(2-t). The proof does not need logarithms or a measure on an infinite set. -/
theorem cost_push {L X Y a b : ℚ}
    (hl : 0≤L) (ha : 0≤a) (hb : 0≤b) (hs : a+b<2)
    (old : Y*(2-a)≤L*(2+a)) (step : X≤Y*(1+b)) :
    X*(2-(b+a))≤L*(2+(b+a)) := by
  have hj : 0<2-a := by linarith
  have hk : 0≤2-(b+a) := by linarith
  have upper : (2+a)*((1+b)*(2-(b+a))) ≤ (2+(b+a))*(2-a) := by
    have hn : 0≤ b*(a*a+b*(2+a)) := by positivity
    linarith only [hn]
  apply le_of_mul_le_mul_right _ hj
  calc
    _ ≤ Y*(1+b)*(2-(b+a))*(2-a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right step hk) hj.le
    _ = Y*(2-a)*((1+b)*(2-(b+a))) := by ring
    _ ≤ L*(2+a)*((1+b)*(2-(b+a))) := mul_le_mul_of_nonneg_right old (by positivity)
    _ = L*((2+a)*((1+b)*(2-(b+a)))) := by ring
    _ ≤ L*((2+(b+a))*(2-a)) := mul_le_mul_of_nonneg_left upper hl
    _ = _ := by ring

theorem accurate_paid {c M : ℕ} {valid : ℕ → Prop} {cost : ℕ → ℚ}
    {L B : ℚ} (hl : 0≤L) (space : B<2)
    (big : ∀ x, valid x → c<3*x)
    (low : ∀ x h, valid x → x<M → finish x h → ratioQ c x h ≤ L)
    (go : ∀ x, valid x → M≤x → hasExit valid c x cost)
    (total : smallTotal (fun i => valid i ∧ M≤i) cost B)
    {x h : ℕ} (hx : valid x) (p : finish x h) :
    ∃ s : Finset ℕ, (∀ i ∈ s, (valid i ∧ M≤i) ∧ ∃ t, t≤h ∧ finish i t) ∧
      0≤∑ i ∈ s, cost i ∧
      ratioQ c x h*(2-∑ i ∈ s, cost i) ≤ L*(2+∑ i ∈ s, cost i) := by
  induction h using Nat.strongRecOn generalizing x with
  | ind h ih =>
    by_cases e : x<M
    · refine ⟨∅,by simp,by simp,?_⟩
      simpa using mul_le_mul_of_nonneg_right (low x h hx e p) (by norm_num : (0:ℚ)≤2)
    obtain ⟨k,d,y,hd,hy,hz,he,hw⟩ := go x hx (by omega)
    obtain ⟨t,rfl,hf,ht⟩ := shorter p hz he hd
    obtain ⟨s,hs,ha,b⟩ := ih (d+t) ht hy hf
    have hxs : x ∉ s := by
      intro h
      obtain ⟨t',ht',hp⟩ := (hs x h).2
      have eq := finish_unique p hp
      omega
    have prop : ∀ i ∈ insert x s, (valid i ∧ M≤i) ∧ ∃ j, j≤k+t ∧ finish i j := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | a
      · exact ⟨⟨hx,by omega⟩,_,le_rfl,p⟩
      obtain ⟨w,j,u,v⟩ := hs i a
      exact ⟨w,j,by omega,v⟩
    have top := lt_of_le_of_lt (total (insert x s) (fun i a => (prop i a).1)) space
    have step := ratio_step (t:=t) (big _ hx) (big _ hy) he hd.le
    have nonneg : 0 ≤ fee c k x d y :=
      div_nonneg (by positivity) (pos_part (big _ hx) _).le
    have sub := mul_le_mul_of_nonneg_left (add_le_add_right hw 1)
      (pos_ratio (big _ hy) (d+t)).le
    refine ⟨insert x s,prop,?_⟩
    rw [Finset.sum_insert hxs] at top ⊢
    exact ⟨add_nonneg (nonneg.trans hw) ha,
      cost_push hl ha (nonneg.trans hw) (by linarith only [top]) b (step.trans sub)⟩

theorem accurate_law {a c B : ℕ} {L : ℚ} {cost : ℕ → ℚ} {u : ℚ}
    (ha : a≤65536) (hc : c<3*a) (hlo : 6≤c) (hl : 0≤L) (small : u<2)
    (room : L*(2+u)<(4/3)*(2-u))
    (low : ∀ x h, unitAbove a x → x<B → finish x h → ratioQ c x h ≤ L)
    (go : ∀ x, unitAbove a x → B≤x → hasExit (unitAbove a) c x cost)
    (total : smallTotal (fun i => unitAbove a i ∧ B≤i) cost u)
    (n t t' : ℕ) (hn : 0<n) (p : hits n t) (q : hits (n+1) t') : law n t t' := by
  refine reduction (fun _ _ hx pf => all_from_units ha hc hlo ?_ hx pf) n t t' hn p q
  intro x h h₀ h₁
  have big (z : ℕ) (hz : unitAbove a z) : c<3*z :=
    lt_of_lt_of_le hc (Nat.mul_le_mul_left _ hz.1)
  obtain ⟨s,hs,_,b⟩ := accurate_paid hl small big low go total h₀ h₁
  have v := total s (fun i a => (hs i a).1)
  have v' := mul_le_mul_of_nonneg_left v hl
  have v'' := mul_le_mul_of_nonneg_left v (pos_ratio (big _ h₀) h).le
  apply lt_of_mul_lt_mul_right _ (show 0≤2-u by linarith only [small])
  linarith only [b,room,v',v'']

end FirstStops
end
