import Mathlib

namespace LagVariationProof
open Finset
open scoped Classical

private def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
private def V (i x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i
private theorem vzero (x : ℕ) : V 0 x = x := rfl
private theorem step (i x : ℕ) : V (i+1) x = T (V i x) := rfl
private theorem vadd (i j x : ℕ) : V (i+j) x = V j (V i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih
private theorem vcomm (i j x : ℕ) : V i (V j x) = V j (V i x) := by
  rw [← vadd, Nat.add_comm j i, vadd]

private def Q (x d : ℕ) := V (3+d) x = V 3 (x+1)
private noncomputable def A (N d : ℕ) : ℕ := ((Icc 1 N).filter (fun x => Q x d)).card
private def Cyc (x : ℕ) := ∃ p : ℕ, 0 < p ∧ V p x = x
private def Uniform (D : ℕ) := ∀ x : ℕ, 0 < x → Cyc x → V D x = x

-- All iterates of a periodic point are periodic with the same return time.
-- A repeated value among M+2 iterates therefore gives a short return to x.
private theorem uniform_of_bound (M : ℕ)
    (h : ∀ x p : ℕ, 0 < x → 0 < p → V p x = x → x ≤ M) :
    ∃ D : ℕ, 0 < D ∧ Uniform D := by
  refine ⟨Nat.factorial (M+1), Nat.factorial_pos _, ?_⟩
  rintro x _ ⟨p, hp, ret⟩
  have short : ∃ q : ℕ, 0 < q ∧ q ≤ M+1 ∧ V q x = x := by
    by_cases small : p ≤ M+1
    · exact ⟨p, hp, small, ret⟩
    have bound (i : ℕ) : V i x ≤ M := by
      by_cases hi : 0 < V i x
      · exact h _ p hi hp (by rw [vcomm, ret])
      omega
    have coll (i j : ℕ) (ij : i < j) (hj : j ∈ range (M+2)) (e : V i x = V j x) :
        ∃ q : ℕ, 0 < q ∧ q ≤ M+1 ∧ V q x = x := by
      have := mem_range.mp hj
      refine ⟨j-i, by omega, by omega, ?_⟩
      have he := congrArg (V (p-i)) e.symm
      rw [← vadd, ← vadd, show j + (p-i) = p+(j-i) by omega, show i+(p-i) = p by omega,
        vadd p (j-i) x, ret] at he
      exact he
    obtain ⟨i, hi, j, hj, ne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (M+2)) (t := range (M+1)) (f := fun i => V i x)
      (by simp) (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (bound i)))
    rcases lt_or_gt_of_ne ne with hij | hji
    · exact coll i j hij hj he
    · exact coll j i hji hi he.symm
  obtain ⟨q, hq, le, e⟩ := short
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hq le
  rw [hk]
  clear hk
  induction k with
  | zero => rw [Nat.mul_zero, vzero]
  | succ k ih => rw [Nat.mul_succ, vadd, ih, e]

private theorem positive (i x : ℕ) (hx : 0 < x) : 0 < V i x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [step]
    unfold T
    split <;> omega

-- A hit which disappears under the shift forces the target to be nonperiodic.
-- Each row therefore contributes at most one such loss.
private def loss (D x d : ℕ) := Q x d ∧ ¬ Q x (d+D)

private theorem loss_unique (D : ℕ) (h : Uniform D) (x i j : ℕ)
    (hi : loss D x i) (hj : loss D x j) (hij : i < j) : False := by
  have he (d k : ℕ) (hd : Q x d) : Q x (d+k) ↔ V k (V 3 (x+1)) = V 3 (x+1) := by
    unfold Q at *
    rw [← Nat.add_assoc, vadd, hd]
  have hc : Cyc (V 3 (x+1)) := by
    refine ⟨j-i, by omega, (he i _ hi.1).mp ?_⟩
    rw [Nat.add_sub_of_le hij.le]
    exact hj.1
  exact hi.2 ((he i D hi.1).mpr (h _ (positive 3 _ (by omega)) hc))

private theorem loss_few (D : ℕ) (h : Uniform D) (x H : ℕ) :
    (∑ d ∈ range H, if loss D x d then 1 else 0) ≤ (1:ℕ) := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  apply card_le_one.mpr
  intro i hi j hj
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  rcases lt_trichotomy i j with hl|he|hg
  · exact False.elim (loss_unique D h x i j h1 h2 hl)
  · exact he
  · exact False.elim (loss_unique D h x j i h2 h1 hg)

private theorem forward (D : ℕ) (_hd : 0 < D) (h : Uniform D) :
    ∀ N H : ℕ, (∑ d ∈ Finset.range H, Nat.dist (A N (d + D)) (A N d)) ≤ (D + 2) * N := by
  intro N H
  let L := fun d => ∑ x ∈ Icc 1 N, if loss D x d then (1:ℕ) else 0
  have rows : (∑ d ∈ range H, L d) ≤ N := by
    unfold L
    rw [sum_comm]
    apply le_trans (sum_le_sum (fun x _ => loss_few D h x H))
    simp [Nat.card_Icc]
  have local_le (d : ℕ) : A N d ≤ A N (d+D) + L d := by
    have eq (j : ℕ) : A N j = ∑ x ∈ Icc 1 N, if Q x j then (1:ℕ) else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rfl
    rw [eq,eq]
    unfold L
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    unfold loss
    split_ifs <;> first | omega | tauto
  have col (d : ℕ) : Nat.dist (A N (d+D)) (A N d) + A N d ≤ A N (d+D) + 2 * L d := by
    have hh := local_le d
    unfold Nat.dist
    omega
  have tot := sum_le_sum (s := range H) fun d _ => col d
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at tot
  have tele : (∑ d ∈ range H, A N (d+D)) ≤ (∑ d ∈ range H, A N d) + D*N := by
    have left := sum_range_add (A N) D H
    have right := sum_range_add (A N) H D
    rw [Nat.add_comm D H] at left
    have bound : (∑ i ∈ range D, A N (H+i)) ≤ D*N := by
      have aux (d : ℕ) : A N d ≤ N := by
        unfold A
        exact le_trans (card_filter_le _ _) (by simp [Nat.card_Icc])
      exact (sum_le_sum (s := range D) (fun i _ => aux (H+i))).trans (by simp)
    simp_rw [Nat.add_comm _ D]
    omega
  rw [Nat.add_mul]
  omega

-- Isolate a single row by subtracting consecutive counting windows.
private theorem row_step (n d : ℕ) :
    A (n+1) d = A n d + (if Q (n+1) d then 1 else 0) := by
  have ss : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  unfold A
  rw [ss,filter_insert]
  split <;> simp

private theorem hit_cost (n d D : ℕ) (h : Q (n+1) d) (hh : ¬ Q (n+1) (d+D)) :
    1 ≤ Nat.dist (A (n+1) (d+D)) (A (n+1) d) + Nat.dist (A n (d+D)) (A n d) := by
  rw [row_step, row_step, ite_eq_left h, ite_eq_right hh]
  unfold Nat.dist
  omega

private theorem many_dates (f : ℕ → ℕ) (p B : ℕ) (hp : 0 < p)
    (hl : ∀ k, 1 ≤ f (k*p)) (hu : ∀ H, (∑ d ∈ range H, f d) ≤ B) : False := by
  let s := (range (B+1)).image (fun k => k*p)
  have hs : s ⊆ range ((B+1)*p) := by
    intro d hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp hk) hp)
  have hb : B+1 ≤ B := calc
    B+1 = ∑ _d ∈ s, (1:ℕ) := by
      have hin : Function.Injective (fun k : ℕ => k*p) := by
        intro a b h
        exact Nat.eq_of_mul_eq_mul_right hp h
      simp [s,card_image_of_injective _ hin]
    _ ≤ ∑ d ∈ s, f d := by
      apply sum_le_sum
      intro d hd
      obtain ⟨k,_,rfl⟩ := mem_image.mp hd
      exact hl k
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Nat.zero_le (f i))).trans (hu _)
  omega

private theorem on_odd (D c p : ℕ) (hc : 0 < c) (ho : c % 2 = 1)
    (hp : 0 < p) (hcy : V p c = c)
    (h : ∀ N H, (∑ d ∈ range H, Nat.dist (A N (d+D)) (A N d)) ≤ (D+2)*N) :
    V D (T c) = T c := by
  have h1 : V 3 (4*c) = T c := by
    change T (T (T (4*c))) = T c
    have e : T (4*c) = 2*c := by unfold T; split <;> omega
    have e' : T (2*c) = c := by unfold T; split <;> omega
    rw [e,e']
  have h2 : V 3 (4*c+1) = T c := by
    change T (T (T (4*c+1))) = T c
    have e : T (4*c+1) = 6*c+2 := by unfold T; split <;> omega
    have e' : T (6*c+2) = 3*c+1 := by unfold T; split <;> omega
    rw [e,e']
    unfold T
    split_ifs <;> omega
  have loop (k : ℕ) : V (k*p) (T c) = T c := by
    induction k with
    | zero => rw [zero_mul, vzero]
    | succ k ih =>
      rw [Nat.succ_mul, vadd, ih]
      change V p (V 1 c) = _
      rw [vcomm, hcy]; rfl
  have hit (d : ℕ) : Q (4*c) d ↔ V d (T c) = T c := by
    unfold Q
    rw [vadd,h1,h2]
  by_contra bad
  let n := 4*c-1
  let f := fun d => Nat.dist (A (n+1) (d+D)) (A (n+1) d) + Nat.dist (A n (d+D)) (A n d)
  apply many_dates f p ((D+2)*(n+1) + (D+2)*n) hp
  · intro k
    refine hit_cost n _ _ ?_ ?_
    · rw [show n+1 = 4*c by unfold n; omega, hit]
      exact loop k
    · rw [show n+1 = 4*c by unfold n; omega, hit, vadd, loop]
      exact bad
  · intro H
    unfold f
    rw [sum_add_distrib]
    exact Nat.add_le_add (h _ _) (h _ _)

private theorem reverse_uniform (D : ℕ)
    (h : ∀ N H, (∑ d ∈ range H, Nat.dist (A N (d+D)) (A N d)) ≤ (D+2)*N) :
    Uniform D := by
  intro c hc hper
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    obtain ⟨p,hp,hcy⟩ := hper
    have ht : V D (T c) = T c := by
      by_cases he : c % 2 = 0
      · refine ih (T c) ?_ ?_ ⟨p,hp,?_⟩
        · unfold T; rw [ite_eq_left he]; omega
        · unfold T; rw [ite_eq_left he]; omega
        · change V p (V 1 c) = _
          rw [vcomm,hcy]; rfl
      exact on_odd D c p hc (by omega) hp hcy h
    have back : V (p-1) (T c) = c := by
      change V (p-1) (V 1 c) = c
      rw [← vadd, show 1+(p-1)=p by omega,hcy]
    calc
      V D c = V D (V (p-1) (T c)) := congrArg (V D) back.symm
      _ = c := by rw [vcomm,ht,back]

-- Clearing the denominators leaves an odd slope and a bounded offset.
private theorem affine_step (n x : ℕ) :
    ∃ a b : ℕ, a % 2 = 1 ∧ b ≤ 4^n ∧ 2^n * V n x = a*x+b := by
  induction n with
  | zero => exact ⟨1,0,by decide,by decide,by simp [vzero]⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,he⟩ := ih
    rw [step, pow_succ 2, pow_succ 4, Nat.mul_assoc (2^n) 2]
    by_cases ho : V n x % 2 = 0
    · have ht : 2 * T (V n x) = V n x := by
        unfold T
        rw [ite_eq_left ho]
        omega
      exact ⟨a,b,ha,by omega,by rw [ht,he]⟩
    · have ht : 2 * T (V n x) = 3 * V n x + 1 := by
        unfold T
        rw [ite_eq_right ho]
        omega
      have hp : 2^n ≤ 4^n := Nat.pow_le_pow_left (by decide) _
      refine ⟨3*a,3*b+2^n,by omega,by omega,?_⟩
      rw [ht, Nat.mul_add, mul_left_comm (2^n) 3, he]
      ring

private theorem fixed_bound (D : ℕ) (hd : 0 < D) (h : Uniform D) :
    ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → V p x = x → x ≤ M := by
  refine ⟨4^D, ?_⟩
  intro x p hx hp hv
  obtain ⟨a,b,ha,hb,he⟩ := affine_step D x
  rw [h x hx ⟨p,hp,hv⟩] at he
  have hle : a ≤ 2^D := le_of_mul_le_mul_right (by omega : a*x ≤ 2^D*x) hx
  have heven : 2^D % 2 = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [pow_succ]
    omega
  have hlt : a+1 ≤ 2^D := by omega
  have hs := Nat.mul_le_mul_right x hlt
  rw [Nat.add_mul,one_mul] at hs
  omega

end LagVariationProof

open LagVariationProof in
theorem Conjectures.Collatz.ImageLagVariation : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let Q : ℕ → ℕ → Prop := fun x d => V (3 + d) x = V 3 (x + 1); let A : ℕ → ℕ → ℕ := fun N d => ((Finset.Icc 1 N).filter (fun x => Q x d)).card; ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → V p x = x → x ≤ M) ↔ (∃ D : ℕ, 0 < D ∧ ∀ N H : ℕ, (∑ d ∈ Finset.range H, Nat.dist (A N (d + D)) (A N d)) ≤ (D + 2) * N)))) := by
  intro T' V' Q' A'
  have agree : A' = A := by
    funext N d
    unfold A' A
    congr 1
    ext i
    simp only [Finset.mem_filter]
    rfl
  rw [agree]
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨D,hd,hu⟩ := uniform_of_bound M hM
    exact ⟨D,hd,forward D hd hu⟩
  · rintro ⟨D,hd,h⟩
    exact fixed_bound D hd (reverse_uniform D h)
