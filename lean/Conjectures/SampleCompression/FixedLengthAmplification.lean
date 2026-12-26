import Mathlib

/-!
# An amplification estimate

Split the retained set into a central choice of 60a out of 120a and
a further 3a positions. The first choice pays the exponential losses,
and the second supplies the required growth with the sample size.
-/

namespace Amplify

private lemma split_count (a m : ℕ) (hm : 2 * (64 * a) ≤ m) :
    (60*a).centralBinom * (m-121*a).choose (3*a) ≤ (m-a).choose (64*a-a) := by
  rw [Nat.centralBinom_eq_two_mul_choose, show m-a = 2*(60*a) + (m-121*a) by omega, Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => (2*(60*a)).choose ij.1 * (m-121*a).choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (60*a,3*a) ∈ Finset.HasAntidiagonal.antidiagonal (64*a-a) by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      change 60*a + 3*a = 64*a-a
      omega)

private lemma tail_count (a m : ℕ) (ha : 0 < a) (hm : 2 * (64 * a) ≤ m) :
    ((m : ℝ) / a / 96) ^ (3*a) ≤ (↑((m-121*a).choose (3*a)) : ℝ) := by
  have h : (m-121*a+1-3*a)^(3*a) ≤ (3*a)^(3*a) * (m-121*a).choose (3*a) := by
    apply (Nat.pow_sub_le_descFactorial (m-121*a) (3*a)).trans
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
  have hreal : ((m-121*a+1-3*a : ℕ) : ℝ)^(3*a) ≤
      (3*(a:ℝ))^(3*a) * (↑((m-121*a).choose (3*a)) : ℝ) := by
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (3*(a:ℝ))^(3*a))
  rw [← mul_pow]
  apply le_trans _ hreal
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hbound : (m:ℝ) ≤ 32 * ((m-121*a+1-3*a : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 32 * (m-121*a+1-3*a) by omega)
  rw [show 3*(a:ℝ)*((m:ℝ)/a/96) = m/32 by field_simp; ring]
  linarith only [hbound]

private lemma absorb (a m : ℕ) (ha : 0 < a) (hm : 2 * (64*a) ≤ m) :
    60*(a:ℝ) * (2*(m:ℝ)*(m+1)) ≤
      ((4:ℝ)^60 * ((m:ℝ)/a/96)^3 * ((a:ℝ)/(Real.exp 1 * m)) / 2^64)^a := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have mp : 0 < (m:ℝ) := zero_lt_one.trans_le hm'
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  let R := (m:ℝ) / a
  have hR : 1 ≤ R := (one_le_div ap).mpr (by exact_mod_cast (show a ≤ m by omega))
  have rp : 0 < R := zero_lt_one.trans_le hR
  have hx : 1/(3*R) ≤ (a:ℝ)/(Real.exp 1 * m) := by
    rw [show 1/(3*R) = (a:ℝ)/(3*m) by unfold R; field_simp]
    exact div_le_div_of_nonneg_left ap.le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) mp.le)
  have hy : 240*(a:ℝ)^3 ≤ 2048^a := by
    have h1 : (240:ℝ) ≤ 256^a :=
      (by norm_num : (240:ℝ) ≤ 256).trans (le_self_pow₀ (by norm_num) ha.ne')
    have h2 : (a:ℝ)^3 ≤ 8^a := by
      rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul, mul_comm 3 a, pow_mul]
      exact pow_le_pow_left₀ ap.le (by exact_mod_cast (Nat.lt_two_pow_self (n:=a)).le) _
    simpa only [← mul_pow, show (256:ℝ) * 8 = 2048 by norm_num] using
      mul_le_mul h1 h2 (by positivity) (by positivity)
  calc
    _ ≤ 60*(a:ℝ) * (2*m*(2*m)) := by
      gcongr
      linarith only [hm']
    _ = 240*(a:ℝ)^3 * R^2 := by unfold R; field_simp; ring
    _ ≤ 2048^a * (R^2)^a :=
      mul_le_mul hy (le_self_pow₀ (one_le_pow₀ hR) ha.ne') (by positivity) (by positivity)
    _ = (2048 * R^2)^a := (mul_pow ..).symm
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ ((4:ℝ)^60 / (96^3 * 3 * 2^64)) * R^2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg R)
        _ = (4:ℝ)^60 * (R/96)^3 * (1/(3*R)) / 2^64 := by
          field_simp
        _ ≤ _ := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx
            (by positivity : 0 ≤ (4:ℝ)^60 * (R/96)^3)) (by positivity)

theorem numeric (a m : ℕ) (ha : 0 < a) (hm : 2 * (64 * a) ≤ m) :
    2 * (m : ℝ) * ((m : ℝ) + 1) ≤
      (↑((m-a).choose (64*a-a)) : ℝ) *
        ((a : ℝ) / (Real.exp 1 * (m : ℝ))) ^ a / (2 : ℝ) ^ (64 * a) := by
  have center : (4:ℝ)^(60*a) ≤ 60*(a:ℝ) * ((60*a).centralBinom : ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom (60*a) (by omega)).le
  have count : (4:ℝ)^(60*a) * ((m:ℝ)/a/96)^(3*a) ≤
      60*(a:ℝ) * (↑((m-a).choose (64*a-a)) : ℝ) := by
    refine (mul_le_mul center (tail_count a m ha hm) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast split_count a m hm) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 60*(a:ℝ))
  refine (absorb a m ha hm).trans ?_
  rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right count (by positivity))
    (by positivity)

end Amplify

namespace Amplify
noncomputable section
open scoped Classical
variable {X : Type} [Fintype X]
abbrev Kernel (X : Type) := Finset (X × Bool) → (X → Bool) → ℝ
def prob (q : Kernel X) (T S : Finset (X × Bool)) : ℝ :=
  ∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0

def average (q : Kernel X) : Kernel X :=
  fun U f => (∑ T ∈ U.powerset, q T f) / (2:ℝ)^U.card

lemma avg_law (q : Kernel X)
    (h : (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1)) :
    (∀ T f, 0 ≤ average q T f) ∧ (∀ T, (∑ f, average q T f) = 1) := by
  constructor
  · exact fun T f => div_nonneg (Finset.sum_nonneg fun i _ => h.1 i f) (by positivity)
  intro T
  unfold average
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [h.2, Finset.card_powerset]

lemma avg_bound {q : Kernel X} (h : ∀ T f, 0 ≤ q T f)
    {T U : Finset (X × Bool)} (htu : T ⊆ U) (S : Finset (X × Bool)) :
    prob q T S / (2:ℝ)^U.card ≤ prob (average q) U S := by
  unfold prob average
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro f _
  split
  · exact div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun A => q A f)
      (fun A _ => h A f) (Finset.mem_powerset.mpr htu)) (by positivity)
  · simp

lemma count_bound {a k m : ℕ} (ha : a ≤ k) (hk : k ≤ m)
    {q : Kernel X} (h : ∀ T f, 0 ≤ q T f) {S T : Finset (X × Bool)}
    (hs : S.card = m) (ht : T ⊆ S) (hc : T.card ≤ a) (v : ℝ)
    (hv : v ≤ prob q T S) :
    ((m - a).choose (k - a) : ℝ) * v / (2:ℝ)^k ≤
      ∑ U ∈ S.powersetCard k, prob (average q) U S := by
  obtain ⟨A, hta, has, hca⟩ := Finset.exists_subsuperset_card_eq ht hc (by omega)
  let B := (S \ A).powersetCard (k-a)
  have rest {V} (hV : V ∈ B) : (A ∪ V) \ A = V := by
    have sub := (Finset.mem_powersetCard.mp hV).1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, (Finset.mem_sdiff.mp (sub h)).2⟩⟩
  let F := B.image (fun V => A ∪ V)
  have card : F.card = (m-a).choose (k-a) := by
    have inj : Set.InjOn (fun V => A ∪ V) ↑B := by
      intro V hV W hW he
      exact (rest hV).symm.trans ((congrArg (fun t => t \ A) he).trans (rest hW))
    unfold F
    rw [Finset.card_image_of_injOn inj]
    unfold B
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset has, hs, hca]
  have subF : F ⊆ S.powersetCard k := by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨v, cv⟩ := Finset.mem_powersetCard.mp hV
    have hd : Disjoint A V := Finset.disjoint_left.mpr fun x hx h => (Finset.mem_sdiff.mp (v h)).2 hx
    refine Finset.mem_powersetCard.mpr ⟨Finset.union_subset has (v.trans Finset.sdiff_subset), ?_⟩
    rw [Finset.card_union_of_disjoint hd, hca, cv, Nat.add_sub_of_le ha]
  calc
    _ = ∑ _U ∈ F, v / (2:ℝ)^k := by rw [Finset.sum_const, card, nsmul_eq_mul, mul_div_assoc]
    _ ≤ ∑ U ∈ F, prob (average q) U S := by
      refine Finset.sum_le_sum fun U hU => ?_
      have cu := (Finset.mem_powersetCard.mp (subF hU)).2
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← cu]
      exact (div_le_div_of_nonneg_right hv (by positivity)).trans
        (avg_bound h (hta.trans Finset.subset_union_left) S)
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg subF fun U _ _ => Finset.sum_nonneg fun f _ => ?_
      split
      · exact div_nonneg (Finset.sum_nonneg fun A _ => h A f) (by positivity)
      · exact le_rfl

end
end Amplify

theorem Conjectures.SampleCompression.FixedLengthAmplification : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let law (X : Type) [Fintype X] (q : Finset (X × Bool) → (X → Bool) → ℝ) : Prop :=
    (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1)
  let hit (X : Type) [Fintype X] (q : Finset (X × Bool) → (X → Bool) → ℝ)
      (T S : Finset (X × Bool)) : ℝ :=
    ∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0
  let short (X : Type) [Fintype X] (H : Set (X → Bool)) (a m : ℕ) : Prop :=
    ∃ q, law X q ∧ ∀ S, real X H S → S.card = m →
      ∃ T : Finset (X × Bool), T ⊆ S ∧ T.card ≤ a ∧
        ((a : ℝ) / (Real.exp 1 * (m : ℝ))) ^ a ≤ hit X q T S
  let many (X : Type) [Fintype X] (H : Set (X → Bool)) (k m : ℕ) : Prop :=
    ∃ q, law X q ∧ ∀ S, real X H S → S.card = m →
      2 * (m : ℝ) * ((m : ℝ) + 1) ≤ ∑ U ∈ S.powersetCard k, hit X q U S
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (a m : ℕ),
    0 < a → 2 * (64*a) ≤ m → short X H a m → many X H (64*a) m) := by
  intro real law hit short many X _ H a m ha hm h
  obtain ⟨q,hq,w⟩ := h
  refine ⟨Amplify.average q, Amplify.avg_law q hq, ?_⟩
  intro S hS hs
  obtain ⟨T,ht,hc,hv⟩ := w S hS hs
  exact (Amplify.numeric a m ha hm).trans
    (Amplify.count_bound (by omega) (by omega) hq.1 hs ht hc _ hv)
