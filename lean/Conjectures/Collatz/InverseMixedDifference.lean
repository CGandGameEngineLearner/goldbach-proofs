import Mathlib
open Finset
namespace MX

def valid (b z : ℕ) : Prop := 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)
instance (b z : ℕ) : Decidable (valid b z) := by unfold valid; infer_instance
def nxt (b z : ℕ) : ℕ := (2 ^ b * z - 1) / 3

def F : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, s, n, _ => Nat.choose n s
  | k+1, s, n, z => 3 * ∑ i ∈ range n, if valid (i+1) z then F k s (n-(i+1)) (nxt (i+1) z) else 0

def E (k s n z : ℕ) : ℤ := F (k+1) s n z - F k (s+1) n z

def units (k : ℕ) := (range (3^(k+1))).filter fun z => z % 3 ≠ 0

def Bal (k : ℕ) (g : ℕ → ℤ) : Prop :=
  (∀ a b : ℕ, a % (3^(k+1)) = b % (3^(k+1)) → g a = g b) ∧ (∑ z ∈ units k, g z) = 0

def step (b : ℕ) (g : ℕ → ℤ) (z : ℕ) : ℤ := if valid b z then g (nxt b z) else 0

open scoped Classical in
noncomputable def A : ℕ → ℕ → ℕ → ℕ → ℕ := fun k s n z => let legal : (Fin k → ℕ) → ℕ → Prop := fun b z => ∃ u : ℕ → ℕ, u 0 = z ∧ ∀ i : Fin k, 0 < b i ∧ 2 ^ (b i) * u i.val % 9 ∈ ({4, 7} : Finset ℕ) ∧ u (i.val + 1) = (2 ^ (b i) * u i.val - 1) / 3; let V := (Finset.univ : Finset (Fin k → Fin (n+1))).filter (fun v => legal (fun i => (v i).val) z ∧ (∑ i : Fin k, (v i).val) ≤ n); 3 ^ k * (∑ v ∈ V, Nat.choose (n - ∑ i : Fin k, (v i).val) s)

private def mxLegal {k : ℕ} (b : Fin k → ℕ) (z : ℕ) : Prop :=
  ∃ u : ℕ → ℕ, u 0 = z ∧ ∀ i : Fin k, 0 < b i ∧ valid (b i) (u i.val) ∧
    u (i.val + 1) = nxt (b i) (u i.val)

private theorem legal_step {k : ℕ} (b : Fin (k+1) → ℕ) (z : ℕ) :
    mxLegal b z ↔ 0 < b 0 ∧ valid (b 0) z ∧
      mxLegal (fun i : Fin k => b i.succ) (nxt (b 0) z) := by
  constructor
  · rintro ⟨u, h0, hu⟩
    have e : 0 < b 0 ∧ valid (b 0) (u 0) ∧ u 1 = nxt (b 0) (u 0) := hu 0
    rw [h0] at e
    exact ⟨e.1, e.2.1, (fun j => u (j+1)), e.2.2, fun i => hu i.succ⟩
  · rintro ⟨hp, hv, u, h0, hu⟩
    let t : ℕ → ℕ := fun
      | 0 => z
      | i+1 => u i
    refine ⟨t, rfl, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hp,hv,h0⟩
    · exact hu j

private def mxCost {k B : ℕ} (v : Fin k → Fin (B+1)) : ℕ :=
  ∑ i : Fin k, (v i).val

open scoped Classical in
private noncomputable def mxV (k n z B : ℕ) : Finset (Fin k → Fin (B+1)) :=
  univ.filter (fun v => mxLegal (fun i => (v i).val) z ∧ mxCost v ≤ n)

private noncomputable def mxW (k s n z B : ℕ) : ℕ :=
  ∑ v ∈ mxV k n z B, Nat.choose (n - mxCost v) s

private theorem mxCost_succ {k B : ℕ} (v : Fin (k+1) → Fin (B+1)) :
    mxCost v = (v 0).val + mxCost (fun i => v i.succ) :=
  Fin.sum_univ_succ (fun i => (v i).val)

private theorem mem_mxV {k n z B : ℕ} (v : Fin (k+1) → Fin (B+1)) :
    v ∈ mxV (k+1) n z B ↔
      0 < (v 0).val ∧ valid (v 0).val z ∧ (v 0).val ≤ n ∧
      (fun i => v i.succ) ∈ mxV k (n-(v 0).val) (nxt (v 0).val z) B := by
  simp only [mxV, mem_filter, mem_univ, true_and, legal_step, mxCost_succ v]
  constructor
  · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
    exact ⟨h₁,h₂,by omega,h₃,by omega⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨⟨h₁,h₂,h₄⟩,by omega⟩

private def prepend {k B : ℕ} (j : Fin (B+1)) (v : Fin k → Fin (B+1)) :
    Fin (k+1) → Fin (B+1) := Fin.cons j v

private theorem prepend_zero {k B : ℕ} (j : Fin (B+1)) (v : Fin k → Fin (B+1)) :
    prepend j v 0 = j := by simp [prepend]

private theorem prepend_tail {k B : ℕ} (j : Fin (B+1)) (v : Fin k → Fin (B+1)) :
    (fun i : Fin k => prepend j v i.succ) = v := by
  funext i
  simp [prepend]

private theorem mxW_fiber (k s n z B i : ℕ) (hn : n ≤ B) (hi : i < n) :
    (∑ v ∈ mxV (k+1) n z B with (v 0).val - 1 = i,
       Nat.choose (n - mxCost v) s) =
      if valid (i+1) z then mxW k s (n-(i+1)) (nxt (i+1) z) B else 0 := by
  let j : Fin (B+1) := ⟨i+1, by omega⟩
  have hj : j.val = i+1 := rfl
  by_cases hv : valid (i+1) z
  · rw [ite_eq_left hv, mxW]
    symm
    refine Finset.sum_bij (fun v _ => prepend j v) ?_ ?_ ?_ ?_
    · intro v h
      rw [mem_filter, mem_mxV, prepend_zero, prepend_tail, hj]
      exact ⟨⟨by omega,hv,by omega,h⟩,by omega⟩
    · intro u _ v _ h
      have e := congrArg (fun w : Fin (k+1) → Fin (B+1) => fun a : Fin k => w a.succ) h
      simpa only [prepend_tail] using e
    · intro v h
      rw [mem_filter,mem_mxV] at h
      have he : (v 0).val = i+1 := by omega
      obtain ⟨⟨_,_,_,ht⟩,_⟩ := h
      rw [he] at ht
      refine ⟨fun a : Fin k => v a.succ, ht, ?_⟩
      funext a
      refine Fin.cases ?_ (fun b => ?_) a
      · rw [prepend_zero]
        exact Fin.ext (hj.trans he.symm)
      · simp [prepend]
    · intro v _
      rw [mxCost_succ (prepend j v), prepend_zero, prepend_tail, hj, Nat.sub_sub]
  · rw [ite_eq_right hv]
    apply Finset.sum_eq_zero
    intro v h
    rw [mem_filter, mem_mxV] at h
    have he : (v 0).val = i+1 := by omega
    exact (hv (he ▸ h.1.2.1)).elim

private theorem mxW_succ (k s n z B : ℕ) (hn : n ≤ B) :
    mxW (k+1) s n z B =
      ∑ i ∈ range n, if valid (i+1) z then mxW k s (n-(i+1)) (nxt (i+1) z) B else 0 := by
  have h : ∀ v ∈ mxV (k+1) n z B, (v 0).val - 1 ∈ range n := by
    intro v hv
    rw [mem_mxV] at hv
    rw [mem_range]
    omega
  unfold mxW at *
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact mxW_fiber k s n z B i hn (mem_range.mp hi)

private theorem mxW_zero (s n z B : ℕ) :
    mxW 0 s n z B = Nat.choose n s := by
  have h (v : Fin 0 → Fin (B+1)) : mxLegal (fun i => (v i).val) z :=
    ⟨fun _ => z, rfl, fun i => Fin.elim0 i⟩
  simp [mxW,mxV,h,mxCost]

private theorem count_general (k s n z B : ℕ) (hn : n ≤ B) :
    F k s n z = (↑(3^k * mxW k s n z B) : ℤ) := by
  induction k generalizing n z with
  | zero => simp [F, mxW_zero]
  | succ k ih =>
    rw [F, mxW_succ k s n z B hn,pow_succ',mul_assoc,Finset.mul_sum _ _ (3^k : ℕ)]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : valid (i+1) z
    · rw [ite_eq_left h, ite_eq_left h]
      exact ih _ _ (by omega)
    · simp [h]

theorem count_exact (k s n z : ℕ) : F k s n z = (↑(A k s n z) : ℤ) := by
  exact count_general k s n z n le_rfl

private def baseW (b z : ℕ) : ℤ := 3 * (if valid b z then 1 else 0) - 1

private theorem baseW_period (z : ℕ) : Function.Periodic (fun b => baseW b z) 6 := by
  intro b
  have he : 2 ^ (b+6) * z % 9 = 2 ^ b * z % 9 := by
    rw [pow_add, mul_right_comm, Nat.mul_mod, show (2:ℕ)^6 % 9 = 1 by decide,
      mul_one, Nat.mod_mod]
  simp [baseW,valid,he]

private theorem baseW_cong (b a c : ℕ) (h : a % 9 = c % 9) :
    baseW b a = baseW b c := by
  have he : 2 ^ b * a % 9 = 2 ^ b * c % 9 := by
    rw [Nat.mul_mod, Nat.mul_mod (2 ^ b) c, h]
  simp [baseW,valid,he]

private theorem baseW_bal (b : ℕ) : Bal 1 (baseW b) := by
  refine ⟨fun a c h => baseW_cong b a c h,?_⟩
  have table : ∀ j : Fin 6, (∑ z ∈ units 1, baseW j.val z) = 0 := by
    decide +kernel
  have he : baseW b = baseW (b % 6) := funext fun z =>
    ((baseW_period z).map_mod_nat b).symm
  rw [he]
  exact table ⟨b % 6, Nat.mod_lt _ (by decide)⟩

private theorem base_zero (s z : ℕ) : E 0 s 0 z = 0 := by
  simp [E,F]

private theorem base_step_zero (n z : ℕ) :
    E 0 0 (n+1) z = E 0 0 n z + baseW (n+1) z := by
  simp only [E,F,Nat.choose_zero_right,Nat.cast_one,Nat.zero_add,Nat.choose_one_right,
    sum_range_succ,Nat.cast_add,baseW]
  ring

private theorem base_step (s n z : ℕ) :
    E 0 (s+1) (n+1) z = E 0 s n z + E 0 (s+1) n z := by
  have hf : F 1 (s+1) (n+1) z = F 1 s n z + F 1 (s+1) n z := by
    simp only [F]
    rw [sum_range_succ,Nat.sub_self,Nat.choose_zero_succ,Nat.cast_zero,ite_self, add_zero,
     ← mul_add,← sum_add_distrib]
    apply congrArg ((3:ℤ) * ·)
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show n + 1 - (i+1) = n - (i+1) + 1 by omega, Nat.choose_succ_succ',
      Nat.cast_add]
    split <;> simp
  unfold E
  rw [hf]
  change _ - (Nat.choose (n+1) ((s+1)+1) : ℤ) =
    (_ - (Nat.choose n (s+1) : ℤ)) + (_ - (Nat.choose n ((s+1)+1) : ℤ))
  rw [Nat.choose_succ_succ',Nat.cast_add]
  ring

private theorem base_bal_add (g h : ℕ → ℤ) (hg : Bal 1 g) (hh : Bal 1 h) :
    Bal 1 (fun z => g z + h z) := by
  refine ⟨fun a b e => congrArg₂ (· + ·) (hg.1 a b e) (hh.1 a b e),?_⟩
  rw [sum_add_distrib,hg.2,hh.2,zero_add]

theorem base_bal (s n : ℕ) : Bal 1 (E 0 s n) := by
  induction n generalizing s with
  | zero => simp [Bal,base_zero]
  | succ n ih =>
    cases s with
    | zero =>
      rw [show E 0 0 (n+1) = fun z => E 0 0 n z + baseW (n+1) z from
        funext (base_step_zero n)]
      exact base_bal_add _ _ (ih 0) (baseW_bal (n+1))
    | succ s =>
      rw [show E 0 (s+1) (n+1) = fun z => E 0 s n z + E 0 (s+1) n z from
        funext (base_step s n)]
      exact base_bal_add _ _ (ih s) (ih (s+1))

private theorem base_period (z : ℕ) (hz : z % 3 ≠ 0) :
    Function.Periodic (fun n => E 0 0 n z) 6 := by
  intro n
  change E 0 0 (n+6) z = E 0 0 n z
  induction n with
  | zero =>
    have table : ∀ r : Fin 9, r.val % 3 ≠ 0 → E 0 0 6 r.val = 0 := by
      decide +kernel
    have hu : z % 9 % 3 ≠ 0 := by omega
    rw [base_zero, (base_bal 0 6).1 z (z % 9) (by change z % 9 = z % 9 % 9; omega)]
    exact table ⟨z % 9,Nat.mod_lt _ (by decide)⟩ hu
  | succ n ih =>
    rw [show n.succ + 6 = n+6+1 by omega, base_step_zero, ih, base_step_zero n,
      show n + 6 + 1 = n+1+6 by omega]
    exact congrArg (E 0 0 n z + ·) (baseW_period z (n+1))

private theorem base_uniform (n z : ℕ) (hz : z % 3 ≠ 0) : |E 0 0 n z| ≤ 3 := by
  have tab : ∀ (j : Fin 6) (r : Fin 9), r.val % 3 ≠ 0 → |E 0 0 j.val r.val| ≤ 3 := by
    decide +kernel
  have hp : E 0 0 (n % 6) z = E 0 0 n z := (base_period z hz).map_mod_nat n
  rw [← hp, (base_bal 0 (n % 6)).1 z (z % 9) (by change z % 9 = z % 9 % 9; omega)]
  exact tab ⟨n % 6,Nat.mod_lt _ (by decide)⟩ ⟨z % 9,Nat.mod_lt _ (by decide)⟩
    (show z % 9 % 3 ≠ 0 by omega)

theorem base_bound (s n z : ℕ) (hz : z % 3 ≠ 0) :
    |E 0 s n z| ≤ 3 * (Nat.choose (n-1) s : ℤ) := by
  induction n generalizing s with
  | zero => rw [base_zero, abs_zero]; positivity
  | succ n ih =>
    cases s with
    | zero => simpa using base_uniform (n+1) z hz
    | succ s =>
      rw [base_step]
      cases n with
      | zero => simp [base_zero]
      | succ n =>
        refine le_trans (abs_add_le _ _) (le_trans (add_le_add (ih s) (ih (s+1))) ?_)
        simp only [Nat.succ_sub_one,Nat.choose_succ_succ,Nat.cast_add]
        exact le_of_eq (by ring)

theorem pow_bij (k z : ℕ) (hz : z % 3 ≠ 0) :
    Set.BijOn (fun i : ℕ => 2^(i+1)*z % (3^(k+1))) (↑(range (2*3^k))) (↑(units k)) := by
  have hd : 3 ∣ 3^(k+1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
  have hc : Nat.Coprime 3 z :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hz (Nat.mod_eq_zero_of_dvd h))
  have ht : Nat.Coprime 3 2 := by decide
  have ho : orderOf (2 : ZMod (3^(k+1))) = 2*3^k := by
    have hm : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hdiv : 2 ∣ orderOf (2 : ZMod (3^(k+1))) := by
      have h := orderOf_map_dvd (ZMod.castHom hd (ZMod 3)).toMonoidHom (2 : ZMod (3^(k+1)))
      change orderOf (ZMod.castHom hd (ZMod 3) 2) ∣ orderOf (2 : ZMod (3^(k+1))) at h
      rwa [map_ofNat, hm] at h
    have hsq : orderOf ((2 : ZMod (3^(k+1)))^2) = 3^k := by
      convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) k using 1
      norm_num
    rw [orderOf_pow_of_dvd (by decide) hdiv] at hsq
    exact (Nat.mul_div_cancel' hdiv).symm.trans (congrArg (2 * ·) hsq)
  have hcard : (units k).card = 2*3^k := by
    have hu : units k = (range (3^(k+1))).filter (fun a => Nat.Coprime (3^(k+1)) a) := by
      ext a
      simp only [units, mem_filter, Nat.coprime_pow_left_iff (Nat.succ_pos k),
        Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, ne_eq]
    rw [hu, ← Nat.totient_eq_card_coprime, Nat.totient_prime_pow_succ Nat.prime_three, mul_comm]
  let f := fun i : ℕ => 2^(i+1)*z % (3^(k+1))
  have hmap : Set.MapsTo f (↑(range (2*3^k))) (↑(units k)) := by
    intro i _
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    dsimp only [f]
    rw [Nat.mod_mod_of_dvd _ hd]
    exact fun h => (Nat.prime_three.coprime_iff_not_dvd.mp
      ((ht.pow_right (i+1)).mul_right hc)) (Nat.dvd_of_mod_eq_zero h)
  have hinj : Set.InjOn f (↑(range (2*3^k))) := by
    intro i hi j hj hij
    change 2^(i+1)*z ≡ 2^(j+1)*z [MOD 3^(k+1)] at hij
    rw [pow_succ 2 i, pow_succ 2 j, mul_assoc, mul_assoc] at hij
    have hp := Nat.ModEq.cancel_right_of_coprime ((ht.mul_right hc).pow_left (k+1)) hij
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hp
    apply pow_injOn_Iio_orderOf (x := (2 : ZMod (3^(k+1)))) _ _ hp
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hi
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hj
  exact ⟨hmap, hinj, Finset.surjOn_of_injOn_of_card_le f hmap hinj (by rw [hcard, card_range])⟩


def pickV (g : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x % 9 ∈ ({4,7} : Finset ℕ) then g (x/3) else 0

lemma pick_period {k : ℕ} {g : ℕ → ℤ} (hg : Bal k g) (x : ℕ) :
    pickV g x = pickV g (x % 3^(k+2)) := by
  have hd : 9 ∣ 3^(k+2) := by rw [pow_add]; exact dvd_mul_left _ _
  unfold pickV
  rw [Nat.mod_mod_of_dvd x hd]
  split
  · apply hg.1
    rw [show 3^(k+2) = 3*3^(k+1) by ring, Nat.mod_mul_right_div_self, Nat.mod_mod]
  · rfl

lemma step_pick (b z : ℕ) (g : ℕ → ℤ) :
    step b g z = pickV g (2^b*z) := by
  unfold step
  by_cases h : valid b z
  · rw [ite_eq_left h]
    unfold pickV
    unfold valid at h
    rw [ite_eq_left h]
    simp only [mem_insert, mem_singleton] at h
    exact congrArg g (by unfold nxt; omega)
  · rw [ite_eq_right h]
    unfold pickV
    unfold valid at h
    rw [ite_eq_right h]

lemma pick_sum (k : ℕ) (g : ℕ → ℤ) :
    ∑ x ∈ units (k+1), pickV g x = ∑ x ∈ units k, g x := by
  unfold pickV
  rw [← sum_filter]
  refine sum_nbij' (fun x => x/3) (fun u => 3*u+1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    simp only [units, mem_filter, mem_range, mem_insert, mem_singleton,
      show 3^(k+1+1) = 3^(k+1)*3 by ring]
    intros
    omega

lemma pow_unit (b z : ℕ) (hz : z % 3 ≠ 0) : 2^b*z % 3 ≠ 0 := by
  simp only [ne_eq, ← Nat.dvd_iff_mod_eq_zero] at hz ⊢
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with h | h
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  · exact hz h

lemma step_bal {k : ℕ} {g : ℕ → ℤ} (hg : Bal k g) (b : ℕ) :
    Bal (k+1) (step b g) := by
  let M := 3^(k+2)
  let f (z : ℕ) := 2^b*z % M
  have hstep (z : ℕ) : step b g z = pickV g (f z) :=
    (step_pick _ _ _).trans (pick_period hg _)
  constructor
  · intro x y he
    rw [hstep, hstep]
    exact congrArg (pickV g) (show f x = f y from Nat.ModEq.mul_left _ he)
  · have hm : ∀ x ∈ units (k+1), f x ∈ units (k+1) := by
      intro x hx
      simp only [units, mem_filter, mem_range] at hx ⊢
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      unfold f M
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
      exact pow_unit _ _ hx.2
    have hi : Set.InjOn f ↑(units (k+1)) := by
      intro x hx y hy he
      have hc : M.Coprime (2^b) :=
        ((show Nat.Coprime 3 2 by decide).pow_left (k+2)).pow_right b
      have hxy : x % M = y % M := Nat.ModEq.cancel_left_of_coprime hc he
      rwa [Nat.mod_eq_of_lt (show x < M from mem_range.mp (mem_filter.mp hx).1),
           Nat.mod_eq_of_lt (show y < M from mem_range.mp (mem_filter.mp hy).1)] at hxy
    have hi' : (units (k+1)).image f = units (k+1) :=
      eq_of_subset_of_card_le (image_subset_iff.mpr hm) (card_image_iff.mpr hi).ge
    calc
      _ = ∑ z ∈ units (k+1), pickV g (f z) := sum_congr rfl fun z _ => hstep z
      _ = 0 := by rw [← sum_image hi, hi', pick_sum, hg.2]

lemma orbit_sum (k z : ℕ) (hz : z % 3 ≠ 0) {g : ℕ → ℤ}
    (hg : Bal k g) (f : ℤ → ℤ) (hf : f 0 = 0) :
    (∑ i ∈ range (2*3^(k+1)), f (step (i+1) g z)) = ∑ u ∈ units k, f (g u) := by
  have H := pow_bij (k+1) z hz
  rw [← pick_sum]
  refine sum_nbij _ (fun x hx => H.1 hx) H.2.1 H.2.2 ?_
  intro a _
  rw [step_pick, pick_period hg]
  simp only [pickV]
  split <;> simp [hf]

lemma orbit_bound {k : ℕ} {g : ℕ → ℤ} (hg : Bal k g)
    (z : ℕ) (hz : z % 3 ≠ 0) (t : ℕ) (A : ℤ)
    (ha : ∀ u : ℕ, u % 3 ≠ 0 → |g u| ≤ A) :
    |∑ i ∈ range t, step (i+1) g z| ≤ (3:ℤ)^k * A := by
  let L := 2*3^(k+1)
  let a := fun i : ℕ => step (i+1) g z
  have block (x : ℕ) (hx : x % 3 ≠ 0) :
      ∑ i ∈ range L, step (i+1) g x = 0 :=
    (orbit_sum k x hx hg id rfl).trans hg.2
  have ht : ∀ m : ℕ, |∑ i ∈ range m, a i| ≤ (3:ℤ)^k * A := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m ≤ L
      · have hb : ∑ i ∈ range m, a i + ∑ i ∈ Ico m L, a i = 0 := by
          rw [sum_range_add_sum_Ico a hm]
          exact block z hz
        have h1 := abs_sum_le_sum_abs a (range m)
        have h2 := abs_sum_le_sum_abs a (Ico m L)
        rw [show (∑ i ∈ Ico m L, a i) = -(∑ i ∈ range m, a i) by omega, abs_neg] at h2
        have hs := add_le_add h1 h2
        rw [sum_range_add_sum_Ico (fun i => |a i|) hm] at hs
        have he : ∑ i ∈ range L, |a i| = ∑ u ∈ units k, |g u| :=
          orbit_sum k z hz hg abs (abs_zero)
        have hu := pow_bij k 1 (by decide)
        have hc : (units k).card = 2*3^k :=
          (card_nbij _ hu.1 hu.2.1 hu.2.2).symm.trans (card_range _)
        have hx := sum_le_sum (s := units k) (fun i hi => ha i (mem_filter.mp hi).2)
        rw [sum_const, nsmul_eq_mul, hc] at hx
        push_cast at hx
        linarith only [hs,he,hx]
      · let r := m-L
        have hpos : 0 < L := by unfold L; positivity
        have hsub := ih r (by unfold r; omega)
        have hshift : (∑ i ∈ range L, a (r+i)) = 0 := by
          rw [← block (2^r*z) (pow_unit r z hz)]
          apply sum_congr rfl
          intro i _
          dsimp only [a]
          rw [step_pick, step_pick, show r+i+1 = i+1+r by omega, pow_add, mul_assoc]
        rw [show m = r+L by unfold r; omega, sum_range_add a, hshift, add_zero]
        exact hsub
  exact ht t

lemma err_step (k s n z : ℕ) :
    E (k+1) s n z = 3 * ∑ i ∈ range n, step (i+1) (E k s (n-(i+1))) z := by
  unfold E
  conv_lhs => rhs; rw [F]
  conv_lhs => lhs; rw [F]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold step
  split <;> simp

lemma err_bal (k s n : ℕ) : Bal (k+1) (E k s n) := by
  induction k generalizing n with
  | zero => exact base_bal s n
  | succ k ih =>
    constructor
    · intro a b hab
      rw [err_step, err_step]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      exact (step_bal (ih _) _).1 a b hab
    · simp only [err_step, ← mul_sum]
      rw [sum_comm]
      rw [sum_eq_zero (fun i _ => (step_bal (ih _) (i+1)).2), mul_zero]

lemma err_pascal (k s n z : ℕ) :
    E k (s+1) (n+1) z = E k s n z + E k (s+1) n z := by
  induction k generalizing n z with
  | zero => exact base_step _ _ _
  | succ k ih =>
    rw [err_step, err_step k, err_step k, sum_range_succ, Nat.sub_self,
      show step (n+1) (E k (s+1) 0) z = 0 by cases k <;> simp [step,E,F], add_zero,
      ← mul_add, ← sum_add_distrib]
    apply congrArg ((3:ℤ)*·)
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show n+1-(i+1) = n-(i+1)+1 by omega]
    simp only [step, ih]
    split <;> simp

lemma err_sum (k s n z : ℕ) :
    E k (s+1) n z = ∑ i ∈ range n, E k s i z := by
  induction n with
  | zero => cases k <;> simp [E,F]
  | succ n ih => rw [err_pascal, ih, sum_range_succ, add_comm]

lemma err_small (k s n z : ℕ) (hn : n < k+1) : E k s n z = 0 := by
  induction k generalizing n z with
  | zero =>
    have : n = 0 := by omega
    rw [this, base_zero]
  | succ k ih =>
    rw [err_step]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun i _ => ?_
    simp only [step, ih (n-(i+1)) (nxt (i+1) z) (by omega), ite_self]

lemma triangle_swap (n : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ i ∈ range n, ∑ j ∈ range (n-(i+1)), f i j) =
    (∑ j ∈ range n, ∑ i ∈ range (n-(j+1)), f i j) := by
  have ht (i : ℕ) : range (n-(i+1)) = (range n).filter (fun j => i+j+1 < n) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  simp only [ht, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [add_comm i j]

lemma err_swap (k s n z : ℕ) :
    E (k+1) (s+1) n z =
    3 * ∑ j ∈ range n, ∑ i ∈ range (n-(j+1)), step (i+1) (E k s j) z := by
  rw [err_step, ← triangle_swap n (fun i j => step (i+1) (E k s j) z)]
  apply congrArg ((3:ℤ)*·)
  refine sum_congr rfl fun i _ => ?_
  unfold step
  split <;> simp_all only [err_sum, sum_const_zero]

lemma pascal_sum (k s n : ℕ) :
    (∑ j ∈ range n, if k+1 ≤ j then (Nat.choose (j-(k+1)) s : ℤ) else 0) =
      (Nat.choose (n-(k+1)) (s+1) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split
    next h =>
      rw [show n+1-(k+1) = n-(k+1)+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
      ring
    next h =>
      rw [show n+1-(k+1) = 0 by omega, show n-(k+1) = 0 by omega, add_zero]

theorem err_bound (k s n z : ℕ) (hk : k ≤ s) (hz : z % 3 ≠ 0) :
    |E k s n z| ≤ (3:ℤ)^((k+1)*(k+2)/2) * (Nat.choose (n-(k+1)) s : ℤ) := by
  induction k generalizing s n z with
  | zero =>
    simpa using base_bound s n z hz
  | succ k ih =>
    cases s with
    | zero => omega
    | succ s =>
      by_cases hn : n = 0
      · subst n
        rw [err_small (k+1) (s+1) 0 z (by omega), abs_zero]
        positivity
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      let C := (3:ℤ)^((k+1)*(k+2)/2)
      let H := fun j : ℕ => if k+1 ≤ j then (Nat.choose (j-(k+1)) s : ℤ) else 0
      have bj (j : ℕ) (u : ℕ) (hu : u % 3 ≠ 0) : |E k s j u| ≤ C * H j := by
        unfold H
        split
        · exact ih s j u (by omega) hu
        next h =>
          rw [err_small k s j u (by omega), abs_zero, mul_zero]
      have hsum := sum_le_sum (s := range m) (fun j _ =>
        orbit_bound (err_bal k s j) z hz (m+1-(j+1)) (C * H j) (bj j))
      have hc : ∑ j ∈ range m, H j = (Nat.choose (m-(k+1)) (s+1) : ℤ) :=
        pascal_sum k s m
      rw [← mul_sum, ← mul_sum, hc] at hsum
      rw [err_swap, sum_range_succ, Nat.sub_self, range_zero, sum_empty, add_zero,
        show m.succ-(k+1+1) = m-(k+1) by omega, abs_mul, abs_of_pos (by decide : (0:ℤ)<3)]
      refine le_trans (mul_le_mul_of_nonneg_left
        ((abs_sum_le_sum_abs _ _).trans hsum) (by decide : (0:ℤ) ≤ 3)) ?_
      unfold C
      rw [show (k+1+1)*(k+1+2)/2 = (k+1)*(k+2)/2 + (k+1) + 1 by
        have h : (k+1+1)*(k+1+2) = (k+1)*(k+2) + 2*(k+1) + 2 := by ring
        omega, pow_add, pow_add]
      apply le_of_eq
      ring
end MX

theorem Conjectures.Collatz.InverseMixedDifference : (by
  classical
  exact (let A : ℕ → ℕ → ℕ → ℕ → ℕ := fun k s n z => let legal : (Fin k → ℕ) → ℕ → Prop := fun b z => ∃ u : ℕ → ℕ, u 0 = z ∧ ∀ i : Fin k, 0 < b i ∧ 2 ^ (b i) * u i.val % 9 ∈ ({4, 7} : Finset ℕ) ∧ u (i.val + 1) = (2 ^ (b i) * u i.val - 1) / 3; let V := (Finset.univ : Finset (Fin k → Fin (n+1))).filter (fun v => legal (fun i => (v i).val) z ∧ (∑ i : Fin k, (v i).val) ≤ n); 3 ^ k * (∑ v ∈ V, Nat.choose (n - ∑ i : Fin k, (v i).val) s); ∀ k s n z : ℕ, 0 < k → k ≤ s + 1 → z % 3 ≠ 0 → let D := 3 ^ (k * (k + 1) / 2) * Nat.choose (n - k) s; A k s n z ≤ A (k-1) (s+1) n z + D ∧ A (k-1) (s+1) n z ≤ A k s n z + D)) := by
  change ∀ k s n z : ℕ, 0 < k → k ≤ s+1 → z % 3 ≠ 0 →
    let D := 3 ^ (k * (k+1) / 2) * Nat.choose (n-k) s
    MX.A k s n z ≤ MX.A (k-1) (s+1) n z + D ∧
    MX.A (k-1) (s+1) n z ≤ MX.A k s n z + D
  rintro (_ | k) s n z hk hs hz
  · omega
  have he := MX.err_bound k s n z (by omega) hz
  rw [MX.E, MX.count_exact, MX.count_exact, abs_le] at he
  let d := 3 ^ ((k+1)*(k+2)/2) * Nat.choose (n-(k+1)) s
  have hd : (d : ℤ) = (3 : ℤ)^((k+1)*(k+2)/2) * (Nat.choose (n-(k+1)) s : ℤ) := by
    simp [d]
  rw [← hd] at he
  change MX.A (k+1) s n z ≤ MX.A k (s+1) n z + d ∧
    MX.A k (s+1) n z ≤ MX.A (k+1) s n z + d
  omega
