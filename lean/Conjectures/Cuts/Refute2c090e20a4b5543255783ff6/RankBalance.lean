import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.RankRows

open Finset
namespace OA09Rank

/- A single evaluation at base 2^40 proves every column identity.
   Each coefficient has absolute value bounded by 179 times 2^27,
   so the evaluation cannot vanish through carries. -/

def base : ℤ := 2^40

lemma spread_spec (l : List ℕ) (h : l.Nodup) :
    (spread l : ℤ) = ∑ x ∈ l.toFinset, base^x := by
  induction l with
  | nil => simp [spread]
  | cons x l ih =>
    rw [List.nodup_cons] at h
    have hx : x ∉ l.toFinset := by simpa using h.1
    change (((1 <<< (40*x)) + spread l : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq,one_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,ih h.2,
      List.toFinset_cons,sum_insert hx,base,pow_mul]

lemma zero_digits (n : ℕ) (f : ℕ → ℤ)
    (bound : ∀ x ∈ range n, |f x| < base)
    (hz : ∑ x ∈ range n, f x * base^x = 0) :
    ∀ x ∈ range n, f x = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let t := ∑ x ∈ range n, f (x+1) * base^x
    have eq : t*base + f 0 = 0 := by
      rw [sum_range_succ'] at hz
      simpa only [t,sum_mul,mul_assoc,pow_succ,pow_zero,mul_one] using hz
    have d : base ∣ f 0 := by
      refine ⟨-t,?_⟩
      linarith only [eq]
    have h0 := Int.eq_zero_of_abs_lt_dvd d (bound 0 (mem_range.mpr (Nat.succ_pos n)))
    rw [h0,add_zero] at eq
    have ht := (mul_eq_zero.mp eq).resolve_right (by decide : base ≠ 0)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun x => f (x+1)) (fun j hj =>
        bound _ (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)))) ht i
        (mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hi)))

lemma sum_loop (l : List ℕ) (h : l.Nodup) (f : ℕ → ℤ) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at h
    have hx : x ∉ l.toFinset := by simpa using h.1
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,sum_insert hx,ih h.2]

def sign (a i x : ℕ) : ℤ := if x ∈ row a i then -1 else 1

lemma weight_spec (a : ℕ) {i : ℕ} (hi : i ∈ I) :
    weight a i = ∑ x ∈ D, sign a i x * base^x := by
  have ho := slot_ok a hi
  have hr : (List.range 171).toFinset = D := by ext x; simp [D]
  rw [weight,spread_spec _ List.nodup_range,spread_spec _ ho.1,hr]
  have h : D.filter (fun x => x ∈ row a i) = (chosen a i).toFinset := by
    ext x
    rw [mem_filter]
    exact ⟨fun hz => hz.2,fun he => ⟨ho.2.2.1 he,he⟩⟩
  rw [← h,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold sign
  split <;> ring

lemma signed_bound (u i : ℕ) : |signed u i| ≤ 134217728 := by
  have h := Nat.mod_lt (u >>> (28*i)) (by decide : 0 < 268435456)
  rw [signed,abs_le]
  constructor <;> omega

lemma valid_ok {a u : ℕ} (h : valid a u = true) : Relation (row a) (signed u) := by
  let f (x : ℕ) := ∑ i ∈ I, signed u i * sign a i x
  have bound (x : ℕ) (_ : x ∈ D) : |f x| < base := by
    calc
      |f x| ≤ ∑ i ∈ I, |signed u i * sign a i x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, (134217728 : ℤ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        have eq : |sign a i x| = 1 := by unfold sign; split <;> simp
        rw [eq,mul_one]
        exact signed_bound _ _
      _ < base := by rw [sum_const,I,card_range]; decide
  have e : (List.range 179).toFinset = I := by ext i; simp [I]
  unfold valid at h
  rw [beq_iff_eq,sum_loop _ List.nodup_range,e] at h
  have hz : ∑ x ∈ D, f x * base^x = 0 := by
    simp only [f,sum_mul]
    rw [sum_comm,← h]
    apply sum_congr rfl
    intro i hi
    rw [weight_spec a hi,mul_sum]
    exact sum_congr rfl (fun x _ => mul_assoc _ _ _)
  intro x hx
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (zero_digits 171 f bound hz x hx)
  rw [sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold sign
  split <;> ring

end OA09Rank
