import Mathlib

namespace GLtwo
noncomputable section
open scoped Classical

def n : ℕ := 10256
def I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
def A := I.filter Nat.Prime
def B := I.filter fun x => (n-x).Prime
def U := I.filter fun x => 19 < (n-x).minFac
def P : Finset ℕ := {3079,3289,3709}
def Q := P.image fun x => x+956
def E := U \ (A ∪ P ∪ Q)
def M (d x : ℕ) :=
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
def J := Finset.Icc 1 n
def valid (X : Finset ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ X, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ X, M d x * w x = 0)
def legal (X W : Finset ℕ) := W ⊆ X ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
def family (X : Finset ℕ) := X.powerset.filter fun W => W.Nonempty ∧ legal X W
def pack (X : Finset ℕ) (t : Finset ℕ → ℝ) :=
  (∀ W ∈ family X, 0 ≤ t W) ∧
  (∀ x ∈ X, (∑ W ∈ family X, if x ∈ W then t W else 0) ≤ 1)
def value (X : Finset ℕ) (t : Finset ℕ → ℝ) := ∑ W ∈ family X, t W * ((W ∩ B).card:ℝ)
def val (X : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ X ∩ B, w x
def opt (X : Finset ℕ) (f t i : ℝ) :=
  (∃ w, valid X w ∧ val X w = f) ∧ (∀ w, valid X w → val X w ≤ f) ∧
  (∃ z, pack X z ∧ value X z = t) ∧ (∀ z, pack X z → value X z ≤ t) ∧
  (∃ W, legal X W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal X W → ((W ∩ B).card:ℝ) ≤ i)
def low (X : Finset ℕ) (f t i : ℝ) :=
  (∃ w, valid X w ∧ val X w = f) ∧ (∃ z, pack X z ∧ value X z = t) ∧
  (∃ W, legal X W ∧ ((W ∩ B).card:ℝ) = i)
def high (X : Finset ℕ) (f t i : ℝ) :=
  (∀ w, valid X w → val X w ≤ f) ∧ (∀ z, pack X z → value X z ≤ t) ∧
  (∀ W, legal X W → ((W ∩ B).card:ℝ) ≤ i)

theorem optOf {X : Finset ℕ} {f t i : ℝ} (hl : low X f t i) (hu : high X f t i) :
    opt X f t i := ⟨hl.1,hu.1,hl.2.1,hu.2.1,hl.2.2,hu.2.2⟩

end
end GLtwo

namespace GLtwo

private def sortedFs (l : List ℕ) (h : l.IsChain (· < ·)) : Finset ℕ :=
  ⟨l, (List.isChain_iff_pairwise.mp h).nodup⟩

def XList : List ℕ := [2565, 2569, 2575, 2583, 2587, 2595, 2607, 2613, 2629, 2635, 2643, 2649, 2653, 2665, 2667, 2673, 2679, 2685, 2695, 2697, 2709, 2715, 2727, 2733, 2737, 2739, 2757, 2763, 2769, 2775, 2779, 2785, 2799, 2805, 2817, 2823, 2835, 2839, 2845, 2847, 2863, 2869, 2877, 2883, 2889, 2893, 2905, 2907, 2923, 2925, 2935, 2943, 2947, 2949, 2959, 2965, 2967, 2973, 2977, 2995, 3003, 3009, 3013, 3027, 3033, 3043, 3045, 3057, 3063, 3069, 3075, 3085, 3087, 3097, 3103, 3105, 3115, 3127, 3129, 3135, 3147, 3153, 3157, 3159, 3175, 3177, 3189, 3195, 3199, 3213, 3219, 3225, 3237, 3243, 3247, 3255, 3265, 3267, 3273, 3279, 3285, 3295, 3297, 3309, 3325, 3339, 3345, 3349, 3355, 3357, 3363, 3367, 3369, 3385, 3387, 3393, 3399, 3409, 3415, 3423, 3427, 3429, 3453, 3465, 3475, 3477, 3489, 3493, 3495, 3505, 3519, 3523, 3525, 3537, 3553, 3555, 3565, 3567, 3573, 3577, 3589, 3595, 3597, 3603, 3615, 3619, 3633, 3649, 3657, 3675, 3679, 3685, 3687, 3693, 3699, 3703, 3705, 3715, 3723, 3729, 3735, 3747, 3757, 3759, 3763, 3765, 3775, 3783, 3787, 3789, 3805, 3807, 3817, 3819, 3825, 3829, 3835, 3849, 3855, 3859, 3867, 3883, 3885, 3895, 3897, 3903, 3913, 3927, 3933, 3937, 3939, 3945, 3955, 3957, 3969, 3973, 3979, 3985, 3987, 3993, 3999, 4009, 4015, 4023, 4039, 4045, 4053, 4059, 4065, 4069, 4077, 4083, 4087, 4095, 4105, 4113, 4123, 4125, 4135, 4137, 4143, 4147, 4149, 4155, 4165, 4167, 4179, 4183, 4189, 4197, 4203, 4207, 4209, 4213, 4225, 4227, 4249, 4267, 4269, 4275, 4279, 4287, 4293, 4303, 4317, 4329, 4333, 4335, 4345, 4353, 4359, 4365, 4375, 4377, 4387, 4389, 4395, 4399, 4405, 4407, 4413, 4417, 4429, 4435, 4443, 4449, 4455, 4465, 4473, 4477, 4479, 4485, 4489, 4515, 4533, 4539, 4543, 4545, 4555, 4557, 4563, 4573, 4585, 4587, 4599, 4605, 4609, 4615, 4617, 4623, 4633, 4645, 4647, 4659, 4669, 4675, 4683, 4687, 4693, 4695, 4699, 4707, 4713, 4717, 4725, 4735, 4737, 4743, 4749, 4753, 4755, 4773, 4777, 4779, 4785, 4795, 4797, 4807, 4815, 4819, 4825, 4827, 4837, 4839, 4843, 4849, 4857, 4863, 4869, 4875, 4885, 4893, 4897, 4905, 4923, 4927, 4945, 4947, 4953, 4959, 4963, 4975, 4977, 4983, 4989, 4995, 5005, 5007, 5019, 5025, 5029, 5035, 5047, 5049, 5065, 5067, 5073, 5079, 5085, 5089, 5103, 5109, 5115, 5127]

def Xs : Finset ℕ := sortedFs XList (by decide +kernel)

def YList : List ℕ := [2565, 2569, 2575, 2583, 2587, 2607, 2613, 2635, 2649, 2653, 2665, 2667, 2673, 2679, 2695, 2697, 2709, 2715, 2727, 2733, 2739, 2757, 2769, 2775, 2779, 2799, 2805, 2823, 2839, 2845, 2863, 2905, 2907, 2923, 2925, 2935, 2947, 2949, 2959, 2973, 3003, 3009, 3013, 3027, 3043, 3045, 3063, 3069, 3097, 3105, 3127, 3129, 3135, 3147, 3153, 3177, 3199, 3213, 3237, 3243, 3255, 3265, 3273, 3279, 3285, 3295, 3297, 3309, 3339, 3345, 3349, 3357, 3385, 3387, 3393, 3399, 3415, 3423, 3427, 3429, 3453, 3465, 3475, 3477, 3493, 3495, 3519, 3523, 3537, 3553, 3555, 3565, 3567, 3577, 3595, 3597, 3603, 3619, 3649, 3657, 3675, 3679, 3685, 3687, 3693, 3703, 3705, 3735, 3765, 3775, 3783, 3787, 3805, 3807, 3829, 3835, 3859, 3867, 3883, 3895, 3897, 3903, 3913, 3927, 3933, 3939, 3945, 3955, 3957, 3969, 3979, 3985, 3987, 3993, 3999, 4009, 4039, 4045, 4053, 4059, 4083, 4105, 4113, 4123, 4125, 4135, 4143, 4155, 4165, 4167, 4183, 4189, 4203, 4209, 4213, 4227, 4249, 4269, 4275, 4303, 4317, 4329, 4333, 4353, 4359, 4375, 4377, 4387, 4389, 4395, 4399, 4405, 4407, 4413, 4417, 4429, 4435, 4443, 4449, 4455, 4465, 4473, 4477, 4515, 4539, 4545, 4555, 4563, 4573, 4587, 4599, 4605, 4609, 4615, 4617, 4633, 4675, 4683, 4687, 4693, 4699, 4725, 4735, 4737, 4749, 4753, 4755, 4773, 4777, 4779, 4785, 4807, 4815, 4819, 4825, 4837, 4839, 4843, 4849, 4857, 4863, 4869, 4875, 4905, 4923, 4947, 4953, 4959, 4975, 4977, 4983, 4995, 5019, 5025, 5029, 5047, 5067, 5085, 5089, 5103, 5109]

def Ys : Finset ℕ := sortedFs YList (by decide +kernel)

end GLtwo

namespace GLtwo
def step (x : ℕ) : Bool :=
  Nat.gcd (10256-x) (Nat.factorial 19) == 1 &&
  Nat.gcd x (Nat.factorial 88) != 1 &&
  !(x ∈ ([3079,3289,3709,4035,4245,4665] : List ℕ))

set_option maxHeartbeats 1200000 in
theorem checkX : (List.range' 2564 2564).filter step = XList := by
  apply eq_of_beq
  decide +kernel

theorem checkY : XList.filter (fun x => Nat.gcd (10256-x) (Nat.factorial 88) == 1) = YList := by
  apply eq_of_beq
  decide +kernel

theorem primeCheck {u : ℕ} (hu : 88 < u) (hu' : u < 89^2) :
    u.Prime ↔ Nat.gcd u (Nat.factorial 88) = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_factorial_iff (by omega : u ≠ 1)]
  constructor
  · intro hp
    rwa [hp.minFac_eq]
  · intro h
    by_contra hnp
    have hlo := Nat.pow_le_pow_left (show 89 ≤ u.minFac by omega) 2
    have hhi := Nat.minFac_sq_le_self (by omega : 0 < u) hnp
    omega

theorem interval_iff (x : ℕ) : x ∈ I ↔ 2564 ≤ x ∧ x < 5128 := by
  rw [I, Finset.mem_filter, Finset.mem_Icc, n]
  omega

private theorem knownQ : Q = {4035,4245,4665} := by
  decide +kernel

theorem eqE : E = Xs := by
  ext x
  change x ∈ E ↔ x ∈ XList
  rw [← checkX, List.mem_filter, List.mem_range'_1, E, Finset.mem_sdiff,
    U, Finset.mem_filter, Finset.mem_union, Finset.mem_union, A, Finset.mem_filter]
  by_cases hx : x ∈ I
  · have hx' := (interval_iff x).mp hx
    have hn : n-x ≠ 1 := by rw [n]; omega
    rw [← Nat.coprime_factorial_iff hn, Nat.coprime_iff_gcd_eq_one,
      primeCheck (by omega : 88 < x) (by omega : x < 89^2), knownQ]
    simp [P, n, hx, step, not_or, and_assoc, or_assoc, hx'.1, show x < 2564+2564 by omega]
  · have hx' := mt (interval_iff x).mpr hx
    simp only [hx, false_and, hx']

theorem gbhit (x : ℕ) (hx : x ∈ Xs) : x ∈ B ↔ Nat.gcd (10256-x) (Nat.factorial 88) = 1 := by
  rw [← eqE] at hx
  have hi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hi' := (interval_iff x).mp hi
  rw [B, Finset.mem_filter, and_iff_right hi, n]
  exact primeCheck (by omega) (by omega)

theorem eqEB : E ∩ B = Ys := by
  rw [eqE]
  ext x
  rw [Finset.mem_inter]
  change x ∈ Xs ∧ x ∈ B ↔ x ∈ YList
  rw [← checkY, List.mem_filter, beq_iff_eq]
  exact and_congr_right (fun hx => gbhit x hx)

theorem bhit (x : ℕ) (hx : x ∈ Xs) : x ∈ B ↔ x ∈ Ys := by
  rw [← eqEB, Finset.mem_inter, eqE, and_iff_right hx]

theorem cards : E.card = 364 ∧ (E ∩ B).card = 241 := by
  rw [eqEB, eqE]
  decide +kernel

end GLtwo

namespace GLtwo
open scoped Classical

noncomputable def mask (W : Finset ℕ) (x : ℕ) : ℝ := if x ∈ W then 1 else 0

private theorem maskBound (W : Finset ℕ) (x : ℕ) :
    0 ≤ mask W x ∧ mask W x ≤ 1 := by
  unfold mask
  split <;> norm_num

private theorem maskSum {X W : Finset ℕ} (hw : W ⊆ X) (f : ℕ → ℝ) :
    (∑ x ∈ X, f x * mask W x) = ∑ x ∈ W, f x := by
  have he : X.filter (fun x => x ∈ W) = W := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hw h,h⟩⟩
  simp only [mask, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, he]

private theorem maskVal {X W : Finset ℕ} (hw : W ⊆ X) :
    val X (mask W) = ((W ∩ B).card : ℝ) := by
  have he : (X ∩ B).filter (fun x => x ∈ W) = W ∩ B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hw h.1,h.2⟩,h.1⟩⟩
  unfold val mask
  rw [← Finset.sum_filter, he, Finset.sum_const, Nat.smul_one_eq_cast]

theorem maskValid {X W : Finset ℕ} (hw : legal X W) :
    valid X (mask W) ∧ val X (mask W) = ((W ∩ B).card : ℝ) := by
  refine ⟨⟨fun x _ => maskBound W x, ?_⟩, maskVal hw.1⟩
  intro d hd
  rw [maskSum hw.1, hw.2 d hd]

private theorem maskFamily {X W : Finset ℕ} (hw : W ∈ family X) : legal X W :=
  (Finset.mem_filter.mp hw).2.2

theorem packValid {X : Finset ℕ} {t : Finset ℕ → ℝ} (ht : pack X t) :
    ∃ w, valid X w ∧ val X w = value X t ∧ ∀ x, (∀ W ∈ family X, x ∉ W) → w x = 0 := by
  let w (x : ℕ) := ∑ W ∈ family X, t W * mask W x
  refine ⟨w, ⟨?_,?_⟩, ?_, ?_⟩
  · intro x hx
    refine ⟨Finset.sum_nonneg fun W hW => mul_nonneg (ht.1 W hW) (maskBound W x).1, ?_⟩
    simpa only [w, mask, mul_ite, mul_one, mul_zero] using ht.2 x hx
  · intro d hd
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun W hW => ?_
    have hw := maskFamily hW
    simp_rw [mul_left_comm (M d _) (t W)]
    rw [← Finset.mul_sum, maskSum hw.1, hw.2 d hd, mul_zero]
  · unfold val value
    simp only [w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W hW => ?_
    rw [← Finset.mul_sum]
    exact congrArg (t W * ·) (maskVal (maskFamily hW).1)
  · intro x hx
    exact Finset.sum_eq_zero fun W hW => by simp [mask, hx W hW]

theorem validTwo {X F₁ F₂ : Finset ℕ} (h₁ : F₁ ⊆ X) (h₂ : F₂ ⊆ X)
    (h : ∀ d ∈ J, (∑ x ∈ F₁, M d x) + (∑ x ∈ F₂, M d x) = 0) :
    ∃ w, valid X w ∧ val X w = (((F₁ ∩ B).card:ℝ) + ((F₂ ∩ B).card:ℝ)) / 2 := by
  let w (x : ℕ) := (mask F₁ x + mask F₂ x) / 2
  refine ⟨w, ⟨?_,?_⟩, ?_⟩
  · intro x _
    obtain ⟨ha,hb⟩ := maskBound F₁ x
    obtain ⟨hc,hd⟩ := maskBound F₂ x
    unfold w
    constructor <;> linarith
  · intro d hd
    simp only [w, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [maskSum h₁, maskSum h₂, h d hd, zero_div]
  · unfold val
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib]
    exact congrArg (· / 2) (congrArg₂ (· + ·) (maskVal h₁) (maskVal h₂))

private noncomputable def massOn (V W : Finset ℕ) : ℝ := if V = W then 1 else 0

private theorem massOnSum {X V : Finset ℕ} (hv : legal X V)
    (f : Finset ℕ → ℝ) (hf : f ∅ = 0) :
    (∑ W ∈ family X, massOn V W * f W) = f V := by
  simp only [massOn, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq]
  by_cases h : V.Nonempty
  · have hm : V ∈ family X :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hv.1,h,hv⟩
    rw [ite_eq_left hm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, hf, ite_self]

theorem packThree {X W₁ W₂ W₃ : Finset ℕ}
    (h₁ : legal X W₁) (h₂ : legal X W₂) (h₃ : legal X W₃) (h : W₁ ∩ W₂ ∩ W₃ = ∅) :
    ∃ t, pack X t ∧ value X t =
      (((W₁ ∩ B).card:ℝ) + ((W₂ ∩ B).card:ℝ) + ((W₃ ∩ B).card:ℝ)) / 2 := by
  let t (W : Finset ℕ) := (massOn W₁ W + massOn W₂ W + massOn W₃ W) / 2
  have ht (f : Finset ℕ → ℝ) (hf : f ∅ = 0) :
      (∑ W ∈ family X, t W * f W) = (f W₁ + f W₂ + f W₃) / 2 := by
    simp only [t, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [massOnSum h₁ f hf, massOnSum h₂ f hf, massOnSum h₃ f hf]
  refine ⟨t, ⟨?_,?_⟩, ht (fun W => ((W ∩ B).card:ℝ)) (by simp)⟩
  · intro W _
    unfold t massOn
    split_ifs <;> norm_num
  · intro x _
    have ha := ht (fun W => mask W x) (by simp [mask])
    simp only [mask, mul_ite, mul_one, mul_zero] at ha
    rw [ha]
    have hn : ¬(x ∈ W₁ ∧ x ∈ W₂ ∧ x ∈ W₃) := by
      rintro ⟨a,b,c⟩
      have hm : x ∈ W₁ ∩ W₂ ∩ W₃ := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨a,b⟩,c⟩
      rw [h] at hm
      exact Finset.notMem_empty x hm
    split_ifs <;> norm_num
    tauto

end GLtwo

namespace GLtwo
noncomputable section

def lowerP : List ℕ := [3079,3289,3709]
def lowerQ : List ℕ := [4035,4245,4665]

def lowerDistances (s a : List ℕ) : List ℕ :=
  s.flatMap fun x => a.map fun p => Nat.dist p x

theorem lowerDistCount (d x : ℕ) (a : List ℕ) (ha : a.Nodup) :
    (a.toFinset.filter fun p => Nat.dist p x = d).card =
      (a.map fun p => Nat.dist p x).count d := by
  have he : (a.toFinset.filter fun p => Nat.dist p x = d) =
      (a.filter fun p => Nat.dist p x == d).toFinset := by
    ext p
    simp
  rw [he, List.toFinset_card_of_nodup (ha.filter _), List.count_eq_length_filter,
    List.filter_map, List.length_map]
  rfl

theorem lowerDistanceSum (s : List ℕ) (d : ℕ) :
    (s.map (M d)).sum =
      ((lowerDistances s lowerP).count d : ℝ) - ((lowerDistances s lowerQ).count d : ℝ) := by
  have hp : P = lowerP.toFinset := by decide +kernel
  have hq : Q = lowerQ.toFinset := by decide +kernel
  have hp' : lowerP.Nodup := by decide
  have hq' : lowerQ.Nodup := by decide
  induction s with
  | nil => simp [lowerDistances]
  | cons x s ih =>
    rw [List.map_cons, List.sum_cons, ih, M, hp, hq,
      lowerDistCount d x lowerP hp', lowerDistCount d x lowerQ hq']
    simp only [lowerDistances, List.flatMap_cons, List.count_append, Nat.cast_add]
    ring

theorem lowerSumZero (s : List ℕ) (he : (lowerDistances s lowerP).isPerm (lowerDistances s lowerQ) = true)
    (d : ℕ) : (s.map (M d)).sum = 0 := by
  rw [lowerDistanceSum, (List.isPerm_iff.mp he).count_eq, sub_self]

theorem lowerLegal {s : List ℕ} {X : Finset ℕ} (hs : s.toFinset ⊆ X)
    (hn : s.Nodup) (he : (lowerDistances s lowerP).isPerm (lowerDistances s lowerQ) = true) :
    legal X s.toFinset := by
  refine ⟨hs, fun d _ => ?_⟩
  rw [List.sum_toFinset _ hn]
  exact lowerSumZero s he d

theorem lowerDouble {s t : List ℕ} (hs : s.Nodup) (ht : t.Nodup)
    (he : (lowerDistances (s ++ t) lowerP).isPerm (lowerDistances (s ++ t) lowerQ) = true) :
    ∀ d ∈ J, (∑ x ∈ s.toFinset, M d x) + (∑ x ∈ t.toFinset, M d x) = 0 := by
  intro d _
  rw [List.sum_toFinset _ hs, List.sum_toFinset _ ht, ← List.sum_append, ← List.map_append]
  exact lowerSumZero _ he d

theorem lowerHits {s : List ℕ}
    (bh : ∀ x : ℕ, x ∈ Xs → (x ∈ B ↔ x ∈ Ys))
    (hs : s.toFinset ⊆ Xs) :
    (s.toFinset ∩ B).card = (s.toFinset ∩ Ys).card := by
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_inter]
  exact and_congr_right fun h => bh x (hs h)

end
end GLtwo

namespace GLtwo

def lwx0 : List ℕ := [2965, 3175, 3309, 3519, 3595, 3805, 3939, 4015, 4149, 4359, 4435, 4779, 2739, 2949, 3369, 4375, 4585, 5005, 2737, 2947, 3367, 3537, 3577, 3747, 3787, 4167, 4207, 4377, 4587, 5007, 3355, 3565, 3759, 3969, 3985, 4389, 2925, 3135, 3555, 4189, 4399, 4819, 3495, 3619, 3705, 3829, 4125, 4249, 2785, 2995, 3415, 4329, 4539, 4959, 2847, 3057, 3477, 4267, 4477, 4897, 3265, 3475, 3849, 3895, 4059, 4479, 3255, 3465, 3859, 3885, 4069, 4489]
theorem lwx0nd : lwx0.Nodup := by decide +kernel
theorem lwx0sub : lwx0.toFinset ⊆ Xs := by decide +kernel
theorem lwx0cnt : (lwx0.toFinset ∩ Ys).card = 47 := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem lwx0le : legal Xs lwx0.toFinset :=
  lowerLegal lwx0sub lwx0nd (by decide +kernel)

def lwx1 : List ℕ := [2965, 3175, 3309, 3519, 3595, 3805, 3939, 4015, 4149, 4359, 4435, 4779, 2739, 2949, 3369, 4375, 4585, 5005, 2737, 2947, 3367, 3537, 3577, 3747, 3787, 4167, 4207, 4377, 4587, 5007, 3355, 3565, 3759, 3969, 3985, 4389, 3135, 3345, 3765, 3979, 4189, 4609, 3495, 3619, 3705, 3829, 4125, 4249, 2785, 2995, 3415, 4329, 4539, 4959, 2847, 3057, 3477, 4267, 4477, 4897, 3265, 3475, 3849, 3895, 4059, 4479, 3465, 3649, 3675, 3859, 4095, 4279]
theorem lwx1nd : lwx1.Nodup := by decide +kernel
theorem lwx1sub : lwx1.toFinset ⊆ Xs := by decide +kernel
theorem lwx1cnt : (lwx1.toFinset ∩ Ys).card = 48 := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem lwx1le : legal Xs lwx1.toFinset :=
  lowerLegal lwx1sub lwx1nd (by decide +kernel)

def lwx2 : List ℕ := [2715, 2925, 3345, 4399, 4609, 5029, 3045, 3255, 3675, 4069, 4279, 4699]
theorem lwx2nd : lwx2.Nodup := by decide +kernel
theorem lwx2sub : lwx2.toFinset ⊆ Xs := by decide +kernel
theorem lwx2cnt : (lwx2.toFinset ∩ Ys).card = 10 := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem lwx2le : legal Xs lwx2.toFinset :=
  lowerLegal lwx2sub lwx2nd (by decide +kernel)

def lwx3 : List ℕ := [2965, 3175, 3309, 3519, 3595, 3805, 3939, 4015, 4149, 4359, 4435, 4779, 2739, 2949, 3369, 4375, 4585, 5005, 3355, 3565, 3759, 3969, 3985, 4389, 3495, 3619, 3705, 3829, 4125, 4249, 2785, 2995, 3415, 4329, 4539, 4959, 2847, 3057, 3477, 4267, 4477, 4897, 3265, 3475, 3849, 3895, 4059, 4479, 2907, 2925, 3135, 3255, 3345, 3367, 3465, 3537, 3577, 3675, 3787, 3859, 3957, 4069, 4167, 4189, 4279, 4399, 4417, 4609, 2697, 3045, 3555, 3747, 3885, 4095, 4377, 4587, 4819, 5029]
theorem lwx3nd : lwx3.Nodup := by decide +kernel
theorem lwx3sub : lwx3.toFinset ⊆ Xs := by decide +kernel
theorem lwx3cnt : (lwx3.toFinset ∩ Ys).card = 55 := by decide +kernel

def lwx4 : List ℕ := [2715, 3157, 3649, 3765, 3979, 4207, 4489, 4699, 4837, 5047, 2907, 2925, 3135, 3255, 3345, 3367, 3465, 3537, 3577, 3675, 3787, 3859, 3957, 4069, 4167, 4189, 4279, 4399, 4417, 4609, 2965, 3175, 3309, 3519, 3595, 3805, 3939, 4015, 4149, 4359, 4435, 4779, 2739, 2949, 3369, 4375, 4585, 5005, 3355, 3565, 3759, 3969, 3985, 4389, 3495, 3619, 3705, 3829, 4125, 4249, 2785, 2995, 3415, 4329, 4539, 4959, 2847, 3057, 3477, 4267, 4477, 4897, 3265, 3475, 3849, 3895, 4059, 4479]
theorem lwx4nd : lwx4.Nodup := by decide +kernel
theorem lwx4sub : lwx4.toFinset ⊆ Xs := by decide +kernel
theorem lwx4cnt : (lwx4.toFinset ∩ Ys).card = 55 := by decide +kernel

theorem lwxDis : lwx0.toFinset ∩ lwx1.toFinset ∩ lwx2.toFinset = ∅ := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem lwxZ : ∀ d ∈ J, (∑ x ∈ lwx3.toFinset, M d x) + (∑ x ∈ lwx4.toFinset, M d x) = 0 :=
  lowerDouble lwx3nd lwx4nd (by decide +kernel)

def lwy0 : List ℕ := [2925, 3135, 3555, 4189, 4399, 4819, 3495, 3619, 3705, 3829, 4125, 4249]
theorem lwy0nd : lwy0.Nodup := by decide +kernel
theorem lwy0sub : lwy0.toFinset ⊆ Ys := by decide +kernel
theorem lwy0cnt : (lwy0.toFinset ∩ Ys).card = 12 := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem lwy0le : legal Ys lwy0.toFinset :=
  lowerLegal lwy0sub lwy0nd (by decide +kernel)

def lwy1 : List ℕ := [3135, 3345, 3765, 3979, 4189, 4609, 3495, 3619, 3705, 3829, 4125, 4249]
theorem lwy1nd : lwy1.Nodup := by decide +kernel
theorem lwy1sub : lwy1.toFinset ⊆ Ys := by decide +kernel
theorem lwy1cnt : (lwy1.toFinset ∩ Ys).card = 12 := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem lwy1le : legal Ys lwy1.toFinset :=
  lowerLegal lwy1sub lwy1nd (by decide +kernel)

def lwy2 : List ℕ := [2715, 2925, 3345, 4399, 4609, 5029]
theorem lwy2nd : lwy2.Nodup := by decide +kernel
theorem lwy2sub : lwy2.toFinset ⊆ Ys := by decide +kernel
theorem lwy2cnt : (lwy2.toFinset ∩ Ys).card = 6 := by decide +kernel
set_option maxHeartbeats 1200000 in
theorem lwy2le : legal Ys lwy2.toFinset :=
  lowerLegal lwy2sub lwy2nd (by decide +kernel)

def lwy3 : List ℕ := [3495, 3619, 3705, 3829, 4125, 4249, 2925, 3135, 3345, 4189, 4399, 4609, 2715, 3765, 4819]
theorem lwy3nd : lwy3.Nodup := by decide +kernel
theorem lwy3sub : lwy3.toFinset ⊆ Ys := by decide +kernel
theorem lwy3cnt : (lwy3.toFinset ∩ Ys).card = 15 := by decide +kernel

def lwy4 : List ℕ := [3555, 3979, 5029, 2925, 3135, 3345, 4189, 4399, 4609, 3495, 3619, 3705, 3829, 4125, 4249]
theorem lwy4nd : lwy4.Nodup := by decide +kernel
theorem lwy4sub : lwy4.toFinset ⊆ Ys := by decide +kernel
theorem lwy4cnt : (lwy4.toFinset ∩ Ys).card = 15 := by decide +kernel

theorem lwyDis : lwy0.toFinset ∩ lwy1.toFinset ∩ lwy2.toFinset = ∅ := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem lwyZ : ∀ d ∈ J, (∑ x ∈ lwy3.toFinset, M d x) + (∑ x ∈ lwy4.toFinset, M d x) = 0 :=
  lowerDouble lwy3nd lwy4nd (by decide +kernel)

end GLtwo

namespace GLtwo

theorem lowerX : low Xs 55 (105/2) 48 := by
  obtain ⟨w, hw, hv⟩ := validTwo lwx3sub lwx4sub lwxZ
  obtain ⟨t, ht, hu⟩ := packThree lwx0le lwx1le lwx2le lwxDis
  refine ⟨⟨w, hw, ?_⟩, ⟨t, ht, ?_⟩, ⟨lwx1.toFinset, lwx1le, ?_⟩⟩
  · rw [hv, lowerHits bhit lwx3sub, lowerHits bhit lwx4sub, lwx3cnt, lwx4cnt]
    norm_num
  · rw [hu, lowerHits bhit lwx0sub, lowerHits bhit lwx1sub, lowerHits bhit lwx2sub,
      lwx0cnt, lwx1cnt, lwx2cnt]
    norm_num
  · rw [lowerHits bhit lwx1sub, lwx1cnt]
    norm_num

theorem lowerY : low Ys 15 15 12 := by
  have hy : Ys ⊆ Xs := by
    rw [← eqEB, ← eqE]
    exact Finset.inter_subset_left
  obtain ⟨w, hw, hv⟩ := validTwo lwy3sub lwy4sub lwyZ
  obtain ⟨t, ht, hu⟩ := packThree lwy0le lwy1le lwy2le lwyDis
  refine ⟨⟨w, hw, ?_⟩, ⟨t, ht, ?_⟩, ⟨lwy1.toFinset, lwy1le, ?_⟩⟩
  · rw [hv, lowerHits bhit (lwy3sub.trans hy), lowerHits bhit (lwy4sub.trans hy),
      lwy3cnt, lwy4cnt]
    norm_num
  · rw [hu, lowerHits bhit (lwy0sub.trans hy), lowerHits bhit (lwy1sub.trans hy),
      lowerHits bhit (lwy2sub.trans hy), lwy0cnt, lwy1cnt, lwy2cnt]
    norm_num
  · rw [lowerHits bhit (lwy1sub.trans hy), lwy1cnt]
    norm_num

end GLtwo

namespace GLtwo
def rowVal (D : ℕ → ℤ) (x : ℕ) : ℤ :=
  D (Nat.dist 3079 x) + D (Nat.dist 3289 x) + D (Nat.dist 3709 x)
    - (D (Nat.dist 4035 x) + D (Nat.dist 4245 x) + D (Nat.dist 4665 x))

def prim (x : ℕ) : ℤ := if Nat.gcd (10256-x) (Nat.factorial 88) = 1 then 1 else 0

def xDual (d : ℕ) : ℤ :=
  (if d < 740 then (if d < 372 then (if d < 206 then (if d < 110 then (if d < 68 then (if d < 24 then (if d < 10 then (if d = 6 then 70 else 0) else (if d < 16 then (if d = 10 then 126 else 0) else (if d = 16 then 42 else 0))) else (if d < 38 then (if d = 24 then -42 else 0) else (if d < 50 then (if d = 38 then -140 else 0) else (if d = 50 then 98 else 0)))) else (if d < 96 then (if d < 78 then (if d = 68 then 84 else 0) else (if d < 90 then (if d = 78 then -28 else 0) else (if d = 90 then -12 else 0))) else (if d < 98 then (if d = 96 then 42 else 0) else (if d < 106 then (if d = 98 then -42 else 0) else (if d = 106 then 21 else 0))))) else (if d < 160 then (if d < 150 then (if d < 120 then (if d = 110 then 14 else 0) else (if d < 138 then (if d = 120 then 54 else 0) else (if d = 138 then 42 else 0))) else (if d < 156 then (if d = 150 then -21 else 0) else (if d < 158 then (if d = 156 then 42 else 0) else (if d = 158 then 21 else 0)))) else (if d < 178 then (if d < 168 then (if d = 160 then 14 else 0) else (if d < 172 then (if d = 168 then -21 else 0) else (if d = 172 then 112 else 0))) else (if d < 188 then (if d < 184 then (if d = 178 then -42 else 0) else (if d = 184 then 36 else 0)) else (if d < 190 then (if d = 188 then 42 else 0) else (if d = 190 then 14 else 0)))))) else (if d < 280 then (if d < 252 then (if d < 236 then (if d < 220 then (if d = 206 then 12 else 0) else (if d < 230 then (if d = 220 then 42 else 0) else (if d = 230 then 14 else 0))) else (if d < 244 then (if d = 236 then -60 else 0) else (if d < 248 then (if d = 244 then 42 else 0) else (if d = 248 then -98 else 0)))) else (if d < 262 then (if d < 258 then (if d = 252 then -21 else 0) else (if d < 260 then (if d = 258 then -42 else 0) else (if d = 260 then 14 else 0))) else (if d < 274 then (if d < 270 then (if d = 262 then 84 else 0) else (if d = 270 then -42 else 0)) else (if d < 276 then (if d = 274 then 42 else 0) else (if d = 276 then 21 else 0))))) else (if d < 318 then (if d < 300 then (if d < 282 then (if d = 280 then 84 else 0) else (if d < 288 then (if d = 282 then 42 else 0) else (if d = 288 then -42 else 0))) else (if d < 314 then (if d = 300 then -30 else 0) else (if d < 316 then (if d = 314 then 21 else 0) else (if d = 316 then 21 else 0)))) else (if d < 324 then (if d < 320 then (if d = 318 then -42 else 0) else (if d < 322 then (if d = 320 then 84 else 0) else (if d = 322 then 126 else 0))) else (if d < 340 then (if d < 336 then (if d = 324 then 14 else 0) else (if d = 336 then 126 else 0)) else (if d < 360 then (if d = 340 then 42 else 0) else (if d = 360 then 21 else 0))))))) else (if d < 520 then (if d < 444 then (if d < 402 then (if d < 384 then (if d < 374 then (if d = 372 then -84 else 0) else (if d < 382 then (if d = 374 then 42 else 0) else (if d = 382 then 49 else 0))) else (if d < 386 then (if d = 384 then 126 else 0) else (if d < 396 then (if d = 386 then -63 else 0) else (if d = 396 then 42 else 0)))) else (if d < 414 then (if d < 406 then (if d = 402 then -42 else 0) else (if d < 412 then (if d = 406 then 42 else 0) else (if d = 412 then 42 else 0))) else (if d < 438 then (if d < 426 then (if d = 414 then -14 else 0) else (if d = 426 then 28 else 0)) else (if d < 440 then (if d = 438 then -42 else 0) else (if d = 440 then 14 else 0))))) else (if d < 474 then (if d < 466 then (if d < 446 then (if d = 444 then 84 else 0) else (if d < 450 then (if d = 446 then 24 else 0) else (if d = 450 then 63 else 0))) else (if d < 468 then (if d = 466 then 42 else 0) else (if d < 472 then (if d = 468 then -42 else 0) else (if d = 472 then 42 else 0)))) else (if d < 494 then (if d < 476 then (if d = 474 then 42 else 0) else (if d < 486 then (if d = 476 then 84 else 0) else (if d = 486 then 77 else 0))) else (if d < 504 then (if d < 498 then (if d = 494 then 21 else 0) else (if d = 498 then -28 else 0)) else (if d < 514 then (if d = 504 then 42 else 0) else (if d = 514 then 42 else 0)))))) else (if d < 610 then (if d < 574 then (if d < 550 then (if d < 532 then (if d = 520 then 14 else 0) else (if d < 540 then (if d = 532 then 84 else 0) else (if d = 540 then -30 else 0))) else (if d < 552 then (if d = 550 then 42 else 0) else (if d < 556 then (if d = 552 then -28 else 0) else (if d = 556 then 42 else 0)))) else (if d < 600 then (if d < 588 then (if d = 574 then 42 else 0) else (if d < 594 then (if d = 588 then -63 else 0) else (if d = 594 then 42 else 0))) else (if d < 606 then (if d < 604 then (if d = 600 then 84 else 0) else (if d = 604 then 18 else 0)) else (if d < 608 then (if d = 606 then 42 else 0) else (if d = 608 then 42 else 0))))) else (if d < 654 then (if d < 636 then (if d < 626 then (if d = 610 then 28 else 0) else (if d < 630 then (if d = 626 then -84 else 0) else (if d = 630 then -42 else 0))) else (if d < 644 then (if d = 636 then -14 else 0) else (if d < 650 then (if d = 644 then 42 else 0) else (if d = 650 then 14 else 0)))) else (if d < 672 then (if d < 666 then (if d = 654 then 84 else 0) else (if d < 668 then (if d = 666 then 42 else 0) else (if d = 668 then 70 else 0))) else (if d < 706 then (if d < 698 then (if d = 672 then -21 else 0) else (if d = 698 then 42 else 0)) else (if d < 728 then (if d = 706 then 42 else 0) else (if d = 728 then 42 else 0)))))))) else (if d < 1284 then (if d < 1008 then (if d < 900 then (if d < 774 then (if d < 756 then (if d < 746 then (if d = 740 then 14 else 0) else (if d < 752 then (if d = 746 then 42 else 0) else (if d = 752 then -42 else 0))) else (if d < 762 then (if d = 756 then 42 else 0) else (if d < 764 then (if d = 762 then -28 else 0) else (if d = 764 then 42 else 0)))) else (if d < 824 then (if d < 776 then (if d = 774 then 98 else 0) else (if d < 822 then (if d = 776 then 63 else 0) else (if d = 822 then -84 else 0))) else (if d < 890 then (if d < 866 then (if d = 824 then 14 else 0) else (if d = 866 then 60 else 0)) else (if d < 896 then (if d = 890 then 21 else 0) else (if d = 896 then -63 else 0))))) else (if d < 940 then (if d < 924 then (if d < 908 then (if d = 900 then 84 else 0) else (if d < 920 then (if d = 908 then -42 else 0) else (if d = 920 then 84 else 0))) else (if d < 930 then (if d = 924 then 42 else 0) else (if d < 936 then (if d = 930 then 12 else 0) else (if d = 936 then 28 else 0)))) else (if d < 986 then (if d < 960 then (if d = 940 then 98 else 0) else (if d < 982 then (if d = 960 then -30 else 0) else (if d = 982 then 84 else 0))) else (if d < 998 then (if d < 990 then (if d = 986 then 42 else 0) else (if d = 990 then -21 else 0)) else (if d < 1000 then (if d = 998 then -21 else 0) else (if d = 1000 then 182 else 0)))))) else (if d < 1088 then (if d < 1040 then (if d < 1022 then (if d < 1012 then (if d = 1008 then 21 else 0) else (if d < 1016 then (if d = 1012 then 28 else 0) else (if d = 1016 then 42 else 0))) else (if d < 1028 then (if d = 1022 then -21 else 0) else (if d < 1030 then (if d = 1028 then 42 else 0) else (if d = 1030 then 14 else 0)))) else (if d < 1060 then (if d < 1044 then (if d = 1040 then 84 else 0) else (if d < 1056 then (if d = 1044 then 112 else 0) else (if d = 1056 then 28 else 0))) else (if d < 1070 then (if d < 1064 then (if d = 1060 then 210 else 0) else (if d = 1064 then 42 else 0)) else (if d < 1086 then (if d = 1070 then 14 else 0) else (if d = 1086 then 42 else 0))))) else (if d < 1154 then (if d < 1110 then (if d < 1100 then (if d = 1088 then -56 else 0) else (if d < 1102 then (if d = 1100 then 56 else 0) else (if d = 1102 then 21 else 0))) else (if d < 1122 then (if d = 1110 then 42 else 0) else (if d < 1130 then (if d = 1122 then 42 else 0) else (if d = 1130 then -42 else 0)))) else (if d < 1190 then (if d < 1160 then (if d = 1154 then 42 else 0) else (if d < 1172 then (if d = 1160 then 14 else 0) else (if d = 1172 then -14 else 0))) else (if d < 1256 then (if d < 1250 then (if d = 1190 then 42 else 0) else (if d = 1250 then 84 else 0)) else (if d < 1266 then (if d = 1256 then 66 else 0) else (if d = 1266 then 70 else 0))))))) else (if d < 1698 then (if d < 1526 then (if d < 1386 then (if d < 1308 then (if d < 1286 then (if d = 1284 then 42 else 0) else (if d < 1298 then (if d = 1286 then 24 else 0) else (if d = 1298 then -14 else 0))) else (if d < 1326 then (if d = 1308 then 42 else 0) else (if d < 1350 then (if d = 1326 then 70 else 0) else (if d = 1350 then 18 else 0)))) else (if d < 1410 then (if d < 1398 then (if d = 1386 then 42 else 0) else (if d < 1404 then (if d = 1398 then 42 else 0) else (if d = 1404 then 42 else 0))) else (if d < 1496 then (if d < 1490 then (if d = 1410 then 42 else 0) else (if d = 1490 then 28 else 0)) else (if d < 1520 then (if d = 1496 then 78 else 0) else (if d = 1520 then 21 else 0))))) else (if d < 1596 then (if d < 1568 then (if d < 1536 then (if d = 1526 then 126 else 0) else (if d < 1548 then (if d = 1536 then 70 else 0) else (if d = 1548 then 35 else 0))) else (if d < 1580 then (if d = 1568 then -42 else 0) else (if d < 1590 then (if d = 1580 then 56 else 0) else (if d = 1590 then 30 else 0)))) else (if d < 1638 then (if d < 1616 then (if d = 1596 then 126 else 0) else (if d < 1620 then (if d = 1616 then 21 else 0) else (if d = 1620 then 21 else 0))) else (if d < 1676 then (if d < 1656 then (if d = 1638 then 21 else 0) else (if d = 1656 then 42 else 0)) else (if d < 1686 then (if d = 1676 then 30 else 0) else (if d = 1686 then 70 else 0)))))) else (if d < 1848 then (if d < 1758 then (if d < 1736 then (if d < 1706 then (if d = 1698 then 126 else 0) else (if d < 1728 then (if d = 1706 then -12 else 0) else (if d = 1728 then 42 else 0))) else (if d < 1740 then (if d = 1736 then 42 else 0) else (if d < 1746 then (if d = 1740 then 42 else 0) else (if d = 1746 then 112 else 0)))) else (if d < 1776 then (if d < 1760 then (if d = 1758 then 119 else 0) else (if d < 1770 then (if d = 1760 then 126 else 0) else (if d = 1770 then 96 else 0))) else (if d < 1800 then (if d < 1790 then (if d = 1776 then 14 else 0) else (if d = 1790 then 98 else 0)) else (if d < 1826 then (if d = 1800 then 42 else 0) else (if d = 1826 then 21 else 0))))) else (if d < 1926 then (if d < 1886 then (if d < 1866 then (if d = 1848 then 63 else 0) else (if d < 1868 then (if d = 1866 then 42 else 0) else (if d = 1868 then 84 else 0))) else (if d < 1898 then (if d = 1886 then -126 else 0) else (if d < 1910 then (if d = 1898 then 42 else 0) else (if d = 1910 then 14 else 0)))) else (if d < 2006 then (if d < 1928 then (if d = 1926 then 42 else 0) else (if d < 1940 then (if d = 1928 then -14 else 0) else (if d = 1940 then 140 else 0))) else (if d < 2036 then (if d < 2030 then (if d = 2006 then 42 else 0) else (if d = 2030 then 126 else 0)) else (if d < 2096 then (if d = 2036 then 42 else 0) else (if d = 2096 then -72 else 0)))))))))

def xCost (d : ℕ) : ℤ :=
  (if d < 3829 then (if d < 3367 then (if d < 3135 then (if d < 2949 then (if d < 2925 then (if d = 2847 then 42 else 0) else (if d = 2925 then 126 else 0)) else (if d < 2995 then (if d = 2949 then 42 else 0) else (if d = 2995 then 168 else 0))) else (if d < 3309 then (if d < 3255 then (if d = 3135 then 126 else 0) else (if d = 3255 then 63 else 0)) else (if d < 3345 then (if d = 3309 then 56 else 0) else (if d = 3345 then 126 else 0)))) else (if d < 3595 then (if d < 3475 then (if d < 3465 then (if d = 3367 then 126 else 0) else (if d = 3465 then 63 else 0)) else (if d < 3577 then (if d = 3475 then 42 else 0) else (if d = 3577 then 126 else 0))) else (if d < 3705 then (if d < 3675 then (if d = 3595 then 84 else 0) else (if d = 3675 then 105 else 0)) else (if d < 3805 then (if d = 3705 then 66 else 0) else (if d = 3805 then 28 else 0))))) else (if d < 4167 then (if d < 3985 then (if d < 3939 then (if d < 3849 then (if d = 3829 then 30 else 0) else (if d = 3849 then 42 else 0)) else (if d < 3969 then (if d = 3939 then 56 else 0) else (if d = 3969 then 28 else 0))) else (if d < 4125 then (if d < 4059 then (if d = 3985 then 133 else 0) else (if d = 4059 then 42 else 0)) else (if d < 4149 then (if d = 4125 then 54 else 0) else (if d = 4149 then 14 else 0)))) else (if d < 4417 then (if d < 4359 then (if d < 4249 then (if d = 4167 then 42 else 0) else (if d = 4249 then 102 else 0)) else (if d < 4389 then (if d = 4359 then 28 else 0) else (if d = 4389 then 7 else 0))) else (if d < 4477 then (if d < 4435 then (if d = 4417 then 105 else 0) else (if d = 4435 then 70 else 0)) else (if d < 4479 then (if d = 4477 then 42 else 0) else (if d < 4585 then (if d = 4479 then 42 else 0) else (if d = 4585 then 84 else 0)))))))

def yDual (d : ℕ) : ℤ :=
  (if d < 760 then (if d < 384 then (if d < 244 then (if d < 120 then (if d < 52 then (if d < 16 then (if d < 10 then (if d = 6 then 2 else 0) else (if d = 10 then 5 else 0)) else (if d < 20 then (if d = 16 then 2 else 0) else (if d < 50 then (if d = 20 then 4 else 0) else (if d = 50 then 5 else 0)))) else (if d < 78 then (if d < 60 then (if d = 52 then 1 else 0) else (if d = 60 then 2 else 0)) else (if d < 96 then (if d = 78 then -10 else 0) else (if d < 106 then (if d = 96 then 4 else 0) else (if d = 106 then 1 else 0))))) else (if d < 188 then (if d < 158 then (if d < 138 then (if d = 120 then 2 else 0) else (if d = 138 then 2 else 0)) else (if d < 160 then (if d = 158 then 1 else 0) else (if d < 172 then (if d = 160 then 1 else 0) else (if d = 172 then 14 else 0)))) else (if d < 220 then (if d < 210 then (if d = 188 then 4 else 0) else (if d = 210 then -1 else 0)) else (if d < 230 then (if d = 220 then 1 else 0) else (if d < 236 then (if d = 230 then 5 else 0) else (if d = 236 then -2 else 0)))))) else (if d < 316 then (if d < 276 then (if d < 258 then (if d < 248 then (if d = 244 then 4 else 0) else (if d = 248 then -14 else 0)) else (if d < 270 then (if d = 258 then -2 else 0) else (if d < 274 then (if d = 270 then -2 else 0) else (if d = 274 then 2 else 0)))) else (if d < 288 then (if d < 280 then (if d = 276 then 7 else 0) else (if d = 280 then 4 else 0)) else (if d < 312 then (if d = 288 then -6 else 0) else (if d < 314 then (if d = 312 then -1 else 0) else (if d = 314 then 1 else 0))))) else (if d < 336 then (if d < 320 then (if d < 318 then (if d = 316 then 1 else 0) else (if d = 318 then -1 else 0)) else (if d < 322 then (if d = 320 then 4 else 0) else (if d < 330 then (if d = 322 then 1 else 0) else (if d = 330 then 2 else 0)))) else (if d < 366 then (if d < 342 then (if d = 336 then 7 else 0) else (if d < 362 then (if d = 342 then -6 else 0) else (if d = 362 then -2 else 0))) else (if d < 374 then (if d = 366 then 2 else 0) else (if d < 378 then (if d = 374 then 2 else 0) else (if d = 378 then -1 else 0))))))) else (if d < 540 then (if d < 466 then (if d < 438 then (if d < 398 then (if d < 396 then (if d = 384 then 3 else 0) else (if d = 396 then 4 else 0)) else (if d < 406 then (if d = 398 then 2 else 0) else (if d < 412 then (if d = 406 then 2 else 0) else (if d = 412 then 1 else 0)))) else (if d < 446 then (if d < 444 then (if d = 438 then -1 else 0) else (if d = 444 then 6 else 0)) else (if d < 450 then (if d = 446 then 2 else 0) else (if d < 458 then (if d = 450 then 4 else 0) else (if d = 458 then 2 else 0))))) else (if d < 494 then (if d < 480 then (if d < 474 then (if d = 466 then 2 else 0) else (if d = 474 then 2 else 0)) else (if d < 486 then (if d = 480 then -4 else 0) else (if d < 488 then (if d = 486 then 11 else 0) else (if d = 488 then 4 else 0)))) else (if d < 516 then (if d < 514 then (if d = 494 then 1 else 0) else (if d = 514 then 2 else 0)) else (if d < 518 then (if d = 516 then 3 else 0) else (if d < 532 then (if d = 518 then 1 else 0) else (if d = 532 then 1 else 0)))))) else (if d < 622 then (if d < 574 then (if d < 550 then (if d < 546 then (if d = 540 then -2 else 0) else (if d = 546 then 2 else 0)) else (if d < 556 then (if d = 550 then 2 else 0) else (if d < 562 then (if d = 556 then 2 else 0) else (if d = 562 then 2 else 0)))) else (if d < 604 then (if d < 600 then (if d = 574 then 2 else 0) else (if d = 600 then 2 else 0)) else (if d < 606 then (if d = 604 then 2 else 0) else (if d < 610 then (if d = 606 then 2 else 0) else (if d = 610 then 9 else 0))))) else (if d < 682 then (if d < 650 then (if d < 626 then (if d = 622 then 1 else 0) else (if d = 626 then -2 else 0)) else (if d < 654 then (if d = 650 then 1 else 0) else (if d < 666 then (if d = 654 then 2 else 0) else (if d = 666 then 2 else 0)))) else (if d < 710 then (if d < 704 then (if d = 682 then 1 else 0) else (if d < 706 then (if d = 704 then 1 else 0) else (if d = 706 then 2 else 0))) else (if d < 738 then (if d = 710 then 2 else 0) else (if d < 752 then (if d = 738 then -1 else 0) else (if d = 752 then -2 else 0)))))))) else (if d < 1196 then (if d < 990 then (if d < 888 then (if d < 846 then (if d < 774 then (if d < 764 then (if d = 760 then 2 else 0) else (if d = 764 then 1 else 0)) else (if d < 806 then (if d = 774 then 11 else 0) else (if d < 822 then (if d = 806 then -2 else 0) else (if d = 822 then -4 else 0)))) else (if d < 858 then (if d < 854 then (if d = 846 then 2 else 0) else (if d = 854 then 1 else 0)) else (if d < 866 then (if d = 858 then -1 else 0) else (if d < 876 then (if d = 866 then 4 else 0) else (if d = 876 then 2 else 0))))) else (if d < 920 then (if d < 896 then (if d < 890 then (if d = 888 then -2 else 0) else (if d = 890 then 9 else 0)) else (if d < 900 then (if d = 896 then -2 else 0) else (if d < 914 then (if d = 900 then 4 else 0) else (if d = 914 then 1 else 0)))) else (if d < 960 then (if d < 940 then (if d = 920 then 2 else 0) else (if d = 940 then 2 else 0)) else (if d < 974 then (if d = 960 then -2 else 0) else (if d < 980 then (if d = 974 then 1 else 0) else (if d = 980 then 4 else 0)))))) else (if d < 1098 then (if d < 1040 then (if d < 1012 then (if d < 1000 then (if d = 990 then -2 else 0) else (if d = 1000 then 9 else 0)) else (if d < 1026 then (if d = 1012 then 10 else 0) else (if d < 1028 then (if d = 1026 then 2 else 0) else (if d = 1028 then 2 else 0)))) else (if d < 1060 then (if d < 1044 then (if d = 1040 then 7 else 0) else (if d = 1044 then 2 else 0)) else (if d < 1064 then (if d = 1060 then 9 else 0) else (if d < 1088 then (if d = 1064 then 1 else 0) else (if d = 1088 then -10 else 0))))) else (if d < 1130 then (if d < 1110 then (if d < 1102 then (if d = 1098 then 2 else 0) else (if d = 1102 then 1 else 0)) else (if d < 1118 then (if d = 1110 then 2 else 0) else (if d < 1122 then (if d = 1118 then -2 else 0) else (if d = 1122 then 2 else 0)))) else (if d < 1160 then (if d < 1134 then (if d = 1130 then 1 else 0) else (if d < 1154 then (if d = 1134 then 2 else 0) else (if d = 1154 then 2 else 0))) else (if d < 1188 then (if d = 1160 then 2 else 0) else (if d < 1190 then (if d = 1188 then 4 else 0) else (if d = 1190 then 2 else 0))))))) else (if d < 1568 then (if d < 1356 then (if d < 1284 then (if d < 1256 then (if d < 1250 then (if d = 1196 then 2 else 0) else (if d = 1250 then 2 else 0)) else (if d < 1268 then (if d = 1256 then 4 else 0) else (if d < 1280 then (if d = 1268 then 1 else 0) else (if d = 1280 then 1 else 0)))) else (if d < 1326 then (if d < 1310 then (if d = 1284 then 2 else 0) else (if d = 1310 then 9 else 0)) else (if d < 1328 then (if d = 1326 then 3 else 0) else (if d < 1338 then (if d = 1328 then 2 else 0) else (if d = 1338 then 2 else 0))))) else (if d < 1526 then (if d < 1398 then (if d < 1386 then (if d = 1356 then 7 else 0) else (if d = 1386 then 3 else 0)) else (if d < 1404 then (if d = 1398 then 2 else 0) else (if d < 1490 then (if d = 1404 then 2 else 0) else (if d = 1490 then 2 else 0)))) else (if d < 1548 then (if d < 1536 then (if d = 1526 then 6 else 0) else (if d = 1536 then 4 else 0)) else (if d < 1550 then (if d = 1548 then 6 else 0) else (if d < 1554 then (if d = 1550 then 1 else 0) else (if d = 1554 then 2 else 0)))))) else (if d < 1758 then (if d < 1686 then (if d < 1596 then (if d < 1592 then (if d = 1568 then -2 else 0) else (if d = 1592 then -2 else 0)) else (if d < 1620 then (if d = 1596 then 4 else 0) else (if d < 1676 then (if d = 1620 then 4 else 0) else (if d = 1676 then 2 else 0)))) else (if d < 1706 then (if d < 1698 then (if d = 1686 then 4 else 0) else (if d = 1698 then 3 else 0)) else (if d < 1728 then (if d = 1706 then 2 else 0) else (if d < 1740 then (if d = 1728 then 2 else 0) else (if d = 1740 then 2 else 0))))) else (if d < 1868 then (if d < 1796 then (if d < 1770 then (if d = 1758 then 10 else 0) else (if d = 1770 then 4 else 0)) else (if d < 1800 then (if d = 1796 then 1 else 0) else (if d < 1820 then (if d = 1800 then 2 else 0) else (if d = 1820 then 2 else 0)))) else (if d < 2006 then (if d < 1886 then (if d = 1868 then 2 else 0) else (if d < 1940 then (if d = 1886 then -6 else 0) else (if d = 1940 then 4 else 0))) else (if d < 2030 then (if d = 2006 then 1 else 0) else (if d < 2096 then (if d = 2030 then 6 else 0) else (if d = 2096 then -4 else 0)))))))))

def yCost (d : ℕ) : ℤ :=
  (if d < 3705 then (if d < 3135 then (if d = 2925 then 6 else 0) else (if d < 3345 then (if d = 3135 then 6 else 0) else (if d = 3345 then 6 else 0))) else (if d < 4125 then (if d < 3829 then (if d = 3705 then 2 else 0) else (if d = 3829 then 2 else 0)) else (if d < 4249 then (if d = 4125 then 2 else 0) else (if d = 4249 then 6 else 0))))

def oddDual (d : ℕ) : ℤ :=
  (if d < 1338 then (if d = 802 then 1 else 0) else (if d < 1548 then (if d = 1338 then 1 else 0) else (if d = 1548 then 1 else 0)))

def triDual (d : ℕ) : ℤ :=
  (if d < 476 then (if d < 266 then (if d = 56 then 1 else 0) else (if d = 266 then 1 else 0)) else (if d < 994 then (if d = 476 then -1 else 0) else (if d < 1320 then (if d = 994 then 1 else 0) else (if d = 1320 then 1 else 0))))

def altDual (d : ℕ) : ℤ :=
  (if d < 664 then (if d < 386 then (if d = 34 then -1 else 0) else (if d < 596 then (if d = 386 then 1 else 0) else (if d = 596 then 1 else 0))) else (if d < 806 then (if d = 664 then 1 else 0) else (if d < 1226 then (if d = 806 then -1 else 0) else (if d = 1226 then 1 else 0))))

end GLtwo

namespace GLtwo

private theorem rowDistance (D : ℕ → ℤ) (hd : D 0 = 0) (V : Finset ℕ)
    (hV : ∀ p ∈ V, p ≤ n) (x : ℕ) (hx : x ≤ n) :
    (∑ d ∈ J, (D d:ℝ) * ((V.filter fun p => Nat.dist p x = d).card:ℝ)) =
      ∑ p ∈ V, (D (Nat.dist p x):ℝ) := by
  have hcard (d : ℕ) : ((V.filter fun p => Nat.dist p x = d).card:ℝ) =
      ∑ p ∈ V, if Nat.dist p x = d then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.smul_one_eq_cast]
  simp only [hcard, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_ite_eq]
  by_cases h : Nat.dist p x = 0
  · simp [h,hd]
  · have hm : Nat.dist p x ∈ J := by
      have hp' := hV p hp
      rw [J, Finset.mem_Icc]
      unfold Nat.dist at *
      omega
    rw [ite_eq_left hm]

private theorem rowExpand (D : ℕ → ℤ) (hd : D 0 = 0) {x : ℕ} (hx : x ∈ Xs) :
    (rowVal D x:ℝ) = ∑ d ∈ J, (D d:ℝ) * M d x := by
  rw [← eqE] at hx
  have hi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hx' : x ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  simp only [M, mul_sub, Finset.sum_sub_distrib]
  rw [rowDistance D hd P (by decide +kernel) x hx', rowDistance D hd Q (by decide +kernel) x hx']
  rw [show Q = {4035,4245,4665} by decide +kernel]
  norm_num [P, rowVal]
  abel_nf

theorem rowZero {X : Finset ℕ} (hX : X ⊆ Xs) {w : ℕ → ℝ} (hw : valid X w)
    (D : ℕ → ℤ) (hd : D 0 = 0) :
    ∑ x ∈ X, (rowVal D x : ℝ) * w x = 0 := by
  trans ∑ x ∈ X, ∑ d ∈ J, (D d:ℝ) * (M d x * w x)
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [rowExpand D hd (hX hx), Finset.sum_mul]
    simp only [mul_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d hd' => ?_
    rw [← Finset.mul_sum, hw.2 d hd', mul_zero]

end GLtwo

namespace GLtwo
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem xRaw : ∀ x ∈ Xs, 42 * prim x ≤ xCost x + rowVal xDual x := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem yRaw : ∀ x ∈ Ys, 2 * prim x ≤ yCost x + rowVal yDual x := by decide +kernel

set_option maxRecDepth 5000 in
theorem xTot : ∑ x ∈ Xs, xCost x = 2310 := by decide +kernel

set_option maxRecDepth 5000 in
theorem yTot : ∑ x ∈ Ys, yCost x = 30 := by decide +kernel

set_option maxRecDepth 5000 in
theorem xPos : ∀ x ∈ Xs, 0 ≤ xCost x := by decide +kernel

set_option maxRecDepth 5000 in
theorem yPos : ∀ x ∈ Ys, 0 ≤ yCost x := by decide +kernel

def tag (j x : ℕ) : ℤ := if x=j then 1 else 0

set_option maxRecDepth 5000 in
theorem oddRaw : ∀ x ∈ Xs, rowVal oddDual x = tag 4417 x - 2 * tag 2697 x := by
  decide +kernel

set_option maxRecDepth 5000 in
theorem triRaw : ∀ x ∈ Xs, rowVal triDual x =
    -tag 2925 x + tag 3135 x + tag 3345 x - 2 * tag 3979 x := by decide +kernel

set_option maxRecDepth 5000 in
theorem altRaw : ∀ x ∈ Xs, rowVal altDual x =
    -tag 3255 x + tag 3465 x + tag 3675 x - 2 * tag 3649 x := by decide +kernel

end GLtwo

namespace GLtwo

theorem dualPenalty {X : Finset ℕ} (hx : X ⊆ Xs) {w : ℕ → ℝ} (hw : valid X w)
    (C D : ℕ → ℤ) (s : ℤ)
    (hc : ∀ x ∈ X, 0 ≤ C x) (hd : D 0 = 0) (h : ∀ x ∈ X, s * prim x ≤ C x + rowVal D x)
    (T : Finset ℕ) (ht : T ⊆ X) :
    (s:ℝ) * val X w + (∑ x ∈ T, (C x:ℝ) * (1-w x)) ≤ ((∑ x ∈ X, C x : ℤ):ℝ) := by
  have score : val X w = ∑ x ∈ X, (prim x:ℝ) * w x := by
    rw [val,← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun x hmem => ?_
    simp only [prim,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,
      gbhit x (hx hmem)]
  have cost := rowZero hx hw D hd
  rw [score,Finset.mul_sum,Int.cast_sum]
  calc
    _ ≤ (∑ x ∈ X, (s:ℝ) * ((prim x:ℝ) * w x)) + (∑ x ∈ X, (C x:ℝ) * (1-w x)) := by
      refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ht ?_)
      intro x hmem _
      exact mul_nonneg (by exact_mod_cast hc x hmem) (sub_nonneg.mpr (hw.1 x hmem).2)
    _ ≤ ∑ x ∈ X, ((C x:ℝ) + (rowVal D x:ℝ) * w x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x hmem => ?_
      have h' : (s:ℝ) * (prim x:ℝ) ≤ (C x:ℝ) + (rowVal D x:ℝ) := by exact_mod_cast h x hmem
      linarith only [mul_le_mul_of_nonneg_right h' (hw.1 x hmem).1]
    _ = _ := by rw [Finset.sum_add_distrib,cost,add_zero]

end GLtwo

namespace GLtwo

theorem marks {X : Finset ℕ} (hx : X ⊆ Xs) {w : ℕ → ℝ} (hw : valid X w) :
    let f := fun x => if x ∈ X then w x else 0
    f 4417 = 2 * f 2697 ∧ -f 2925 + f 3135 + f 3345 = 2 * f 3979 ∧
      -f 3255 + f 3465 + f 3675 = 2 * f 3649 := by
  intro f
  have get (j : ℕ) : ∑ x ∈ X, (tag j x:ℝ) * w x = f j := by
    simp only [tag,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',f]
  have z (D G : ℕ → ℤ) (hd : D 0 = 0) (hG : ∀ x ∈ Xs, rowVal D x = G x) :
      ∑ x ∈ X, (G x:ℝ) * w x = 0 := by
    rw [← rowZero hx hw D hd]
    refine Finset.sum_congr rfl fun x h => ?_
    rw [hG x (hx h)]
  have h₁ := z oddDual (fun x => tag 4417 x - 2 * tag 2697 x) (by decide) oddRaw
  have h₂ := z triDual (fun x => -tag 2925 x + tag 3135 x + tag 3345 x - 2 * tag 3979 x)
    (by decide) triRaw
  have h₃ := z altDual (fun x => -tag 3255 x + tag 3465 x + tag 3675 x - 2 * tag 3649 x)
    (by decide) altRaw
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum, get, sub_eq_zero] at h₁
  simp only [Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, sub_mul,
    neg_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, get, sub_eq_zero] at h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end GLtwo

namespace GLtwo

set_option maxRecDepth 5000 in
theorem penX {w : ℕ → ℝ} (hw : valid Xs w) :
    42 * val Xs w + (126*(1-w 2925) + 126*(1-w 3135) + 126*(1-w 3345) + 63*(1-w 3255) + 63*(1-w 3465) + 105*(1-w 3675) + 105*(1-w 4417)) ≤ 2310 := by
  have hs : ({2925,3135,3345,3255,3465,3675,4417} : Finset ℕ) ⊆ Xs := by decide +kernel
  have he := dualPenalty (Finset.Subset.refl Xs) hw xCost xDual 42 xPos (by decide +kernel) xRaw _ hs
  rw [xTot, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show xCost 2925 = 126 by decide +kernel,
    show xCost 3135 = 126 by decide +kernel,
    show xCost 3345 = 126 by decide +kernel,
    show xCost 3255 = 63 by decide +kernel,
    show xCost 3465 = 63 by decide +kernel,
    show xCost 3675 = 105 by decide +kernel,
    show xCost 4417 = 105 by decide +kernel] at he
  norm_num only [Int.cast_ofNat] at he
  linarith only [he]

set_option maxRecDepth 5000 in
theorem penY {w : ℕ → ℝ} (hw : valid Ys w) :
    2 * val Ys w + (6*(1-w 2925) + 6*(1-w 3135) + 6*(1-w 3345)) ≤ 30 := by
  have hs : ({2925,3135,3345} : Finset ℕ) ⊆ Ys := by decide +kernel
  have he := dualPenalty (show Ys ⊆ Xs by rw [← eqEB, ← eqE]; exact Finset.inter_subset_left) hw yCost yDual 2 yPos (by decide +kernel) yRaw _ hs
  rw [yTot, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show yCost 2925 = 6 by decide +kernel,
    show yCost 3135 = 6 by decide +kernel,
    show yCost 3345 = 6 by decide +kernel] at he
  norm_num only [Int.cast_ofNat] at he
  linarith only [he]

end GLtwo

namespace GLtwo

private theorem binTriangle {W : Finset ℕ} {a b c d : ℕ}
    (he : -mask W a + mask W b + mask W c = 2 * mask W d) :
    mask W a + mask W b + mask W c ≤ 2 := by
  unfold mask at he ⊢
  split_ifs at he ⊢ <;> norm_num at he <;> norm_num

theorem binLoss {X W : Finset ℕ} (hw : legal X W)
    (hm : let f := fun x => if x ∈ X then mask W x else 0
          f 4417 = 2 * f 2697 ∧
          -f 2925 + f 3135 + f 3345 = 2 * f 3979 ∧
          -f 3255 + f 3465 + f 3675 = 2 * f 3649) :
    4417 ∉ W ∧
    mask W 2925 + mask W 3135 + mask W 3345 ≤ 2 ∧
    mask W 3255 + mask W 3465 + mask W 3675 ≤ 2 := by
  have he (x : ℕ) : (if x ∈ X then mask W x else 0) = mask W x := by
    by_cases h : x ∈ X
    · rw [ite_eq_left h]
    · have h' : x ∉ W := fun ha => h (hw.1 ha)
      simp only [mask, ite_eq_right h', ite_self]
  simp only [he] at hm
  obtain ⟨h₁,h₂,h₃⟩ := hm
  refine ⟨?_, binTriangle h₂, binTriangle h₃⟩
  intro h
  unfold mask at h₁
  rw [ite_eq_left h] at h₁
  split at h₁ <;> norm_num at h₁

end GLtwo

namespace GLtwo
open scoped Classical

def measured (X : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  let f := fun x => if x ∈ X then w x else 0
  f 4417 = 2 * f 2697 ∧
    -f 2925 + f 3135 + f 3345 = 2 * f 3979 ∧
    -f 3255 + f 3465 + f 3675 = 2 * f 3649

private theorem boundX {w : ℕ → ℝ} (h : valid Xs w) :
    126*(1-w 2925) + 126*(1-w 3135) + 126*(1-w 3345) +
    63*(1-w 3255) + 63*(1-w 3465) + 105*(1-w 3675) ≥ 0 := by
  linarith only [(h.1 2925 (by decide +kernel)).2, (h.1 3135 (by decide +kernel)).2,
    (h.1 3345 (by decide +kernel)).2, (h.1 3255 (by decide +kernel)).2,
    (h.1 3465 (by decide +kernel)).2, (h.1 3675 (by decide +kernel)).2]

theorem upperX
    (hm : ∀ {w}, valid Xs w → measured Xs w)
    (hp : ∀ {w}, valid Xs w →
     42 * val Xs w + (126*(1-w 2925) + 126*(1-w 3135) + 126*(1-w 3345) +
     63*(1-w 3255) + 63*(1-w 3465) + 105*(1-w 3675) + 105*(1-w 4417)) ≤ 2310) :
    high Xs 55 (105/2) 48 := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    linarith only [boundX hw, hp hw, (hw.1 4417 (by decide +kernel)).2]
  · intro t ht
    obtain ⟨w, hw, hv, hz⟩ := packValid ht
    have ha : w 4417 = 0 := by
      apply hz
      intro W hW
      have h := (Finset.mem_filter.mp hW).2.2
      exact (binLoss h (hm (maskValid h).1)).1
    rw [← hv]
    linarith only [boundX hw, hp hw, ha]
  · intro W hW
    obtain ⟨hw,hv⟩ := maskValid hW
    obtain ⟨ha, hb, hc⟩ := binLoss hW (hm hw)
    have hz : mask W 4417 = 0 := ite_eq_right ha
    rw [← hv]
    linarith only [hz, hb, hc, hp hw, (hw.1 3675 (by decide +kernel)).2]

theorem upperY
    (hm : ∀ {w}, valid Ys w → measured Ys w)
    (hp : ∀ {w}, valid Ys w →
      2 * val Ys w + (6*(1-w 2925) + 6*(1-w 3135) + 6*(1-w 3345)) ≤ 30) :
    high Ys 15 15 12 := by
  have hy (w) (h : valid Ys w) : val Ys w ≤ 15 := by
    linarith only [hp h, (h.1 2925 (by decide +kernel)).2,
      (h.1 3135 (by decide +kernel)).2, (h.1 3345 (by decide +kernel)).2]
  refine ⟨hy,?_,?_⟩
  · intro t ht
    obtain ⟨w, hw, hv, _⟩ := packValid ht
    rw [← hv]
    exact hy w hw
  · intro W hW
    obtain ⟨hw,hv⟩ := maskValid hW
    have h := (binLoss hW (hm hw)).2.1
    rw [← hv]
    linarith only [hp hw, h]

theorem ysSub : Ys ⊆ Xs := by
  rw [← eqEB, ← eqE]
  exact Finset.inter_subset_left

end GLtwo

namespace GLtwo

theorem fixedSets : P ∪ Q ⊆ B ∧ Disjoint Q A ∧ (P ∩ A).card = 2 := by
  have hb : ∀ x ∈ P ∪ Q, 2564 ≤ x ∧ x < 5128 ∧ Nat.gcd (10256-x) (Nat.factorial 88) = 1 := by
    decide +kernel
  have ha : ∀ x ∈ P ∪ Q, (x ∈ A ↔ Nat.gcd x (Nat.factorial 88) = 1) := by
    intro x hx
    obtain ⟨h₁,h₂,_⟩ := hb x hx
    rw [A, Finset.mem_filter, interval_iff, and_iff_right ⟨h₁,h₂⟩, primeCheck (by omega) (by omega)]
  have hq : ∀ x ∈ Q, Nat.gcd x (Nat.factorial 88) ≠ 1 := by decide +kernel
  have he : P ∩ A = P.filter (fun x => Nat.gcd x (Nat.factorial 88) = 1) := by
    ext x
    rw [Finset.mem_inter, Finset.mem_filter]
    exact and_congr_right (fun hx => ha x (Finset.mem_union_left Q hx))
  refine ⟨?_, Finset.disjoint_left.mpr ?_, by rw [he]; decide +kernel⟩
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hb x hx
    rw [B, Finset.mem_filter, interval_iff, n]
    exact ⟨⟨h₁,h₂⟩,(primeCheck (by omega) (by omega)).mpr h₃⟩
  · intro x hx h
    exact hq x hx ((ha x (Finset.mem_union_right P hx)).mp h)

end GLtwo

theorem Conjectures.TriangleLogSaving.Gl02 : (open scoped Classical in
let n : ℕ := 10256
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => 19 < (n-x).minFac
let P : Finset ℕ := {3079,3289,3709}
let Q := P.image fun x => x+956
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
P ∪ Q ⊆ B ∧ Disjoint Q A ∧ (P ∩ A).card = 2 ∧
 E.card = 364 ∧ (E ∩ B).card = 241 ∧
 opt E 55 (105/2) 48 ∧ opt (E ∩ B) 15 15 12) := by
  classical
  intro n I A B U P Q E M J opt
  have link (X : Finset ℕ) (f t i : ℝ) (h : GLtwo.opt X f t i) : opt X f t i := by
    let fm := X.powerset.filter (fun W => W.Nonempty ∧ W ⊆ X ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0)
    have hf : GLtwo.family X = fm := by
      ext W
      unfold fm
      rw [GLtwo.family, Finset.mem_filter, Finset.mem_filter]
      rfl
    unfold GLtwo.opt GLtwo.pack GLtwo.value at h
    rw [hf] at h
    exact h
  have hx := GLtwo.optOf GLtwo.lowerX
    (GLtwo.upperX (fun h => GLtwo.marks (Finset.Subset.refl _) h) GLtwo.penX)
  have hy := GLtwo.optOf GLtwo.lowerY
    (GLtwo.upperY (fun h => GLtwo.marks GLtwo.ysSub h) GLtwo.penY)
  rw [← GLtwo.eqE] at hx
  rw [← GLtwo.eqEB] at hy
  exact ⟨GLtwo.fixedSets.1, GLtwo.fixedSets.2.1, GLtwo.fixedSets.2.2,
    GLtwo.cards.1, GLtwo.cards.2, link _ _ _ _ hx, link _ _ _ _ hy⟩
