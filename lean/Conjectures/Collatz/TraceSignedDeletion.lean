import Mathlib

open Finset

namespace GraphDeletion

def ch (S A : Finset ℕ) : ℝ := ∏ i ∈ A, if i ∈ S then (-1 : ℝ) else 1

theorem swap (S A : Finset ℕ) : ch S A = ch A S := by
  unfold ch
  rw [← prod_filter, ← prod_filter, filter_mem_eq_inter, filter_mem_eq_inter, inter_comm]

theorem orth {S T E : Finset ℕ} (hS : S ⊆ E) (hT : T ⊆ E) :
    ∑ A ∈ E.powerset, ch S A * ch T A = if S = T then (2 : ℝ)^E.card else 0 := by
  let f := fun i => (if i ∈ S then (-1 : ℝ) else 1) * (if i ∈ T then (-1 : ℝ) else 1)
  have h : ∑ A ∈ E.powerset, ch S A * ch T A = ∏ i ∈ E, (f i + 1) := by
    rw [prod_add f (fun _ => (1 : ℝ))]
    simp only [f, ch, prod_mul_distrib, prod_const_one, mul_one]
  rw [h]
  split
  · subst T
    rw [← prod_const]
    refine prod_congr rfl fun i _ => ?_
    unfold f
    split <;> norm_num
  · rename_i hst
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! hh
      exact hst (Finset.ext hh)
    have hie : i ∈ E := by
      by_contra he
      exact hi ⟨fun a => (he (hS a)).elim, fun a => (he (hT a)).elim⟩
    apply prod_eq_zero hie
    unfold f
    split_ifs <;> first | tauto | norm_num

theorem parseval {ι : Type*} (P : Finset ι) (E : Finset ℕ) (L : ι → Finset ℕ)
    (c : ι → ℝ) (h : ∀ i ∈ P, L i ⊆ E) (hi : Set.InjOn L P) :
    ∑ A ∈ E.powerset, (∑ i ∈ P, c i * ch (L i) A)^2 =
      (2 : ℝ)^E.card * ∑ i ∈ P, c i ^ 2 := by
  classical
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hii => ?_
  rw [sum_comm, sum_eq_single_of_mem i hii]
  · simp_rw [mul_mul_mul_comm (c i) _ (c i), ← mul_sum, orth (h i hii) (h i hii)]
    simp [mul_comm]
  · intro j hj hji
    have hne : L i ≠ L j := fun hl => hji (hi hii hj hl).symm
    simp_rw [mul_mul_mul_comm (c j) _ (c i), ← mul_sum, orth (h j hj) (h i hii), ite_eq_right hne.symm]
    simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def labels (v : ι → ℕ) (p : Equiv.Perm ι) : Finset ℕ :=
  (univ.filter fun i => p i ≠ i).image v

theorem mem_labels {v : ι → ℕ} (hv : Function.Injective v) (i : ι) (p : Equiv.Perm ι) :
    v i ∈ labels v p ↔ p i ≠ i := by
  simp [labels, hv.eq_iff]

def good (v : ι → ℕ) (F : ℕ → ℕ) (R : Finset ℕ) : Finset (Equiv.Perm ι) := by
  classical
  exact univ.filter fun p => ∀ i, p i ≠ i → v i ∉ R ∧ F (v i) = v (p i)

variable {v : ι → ℕ} {F : ℕ → ℕ} {E R : Finset ℕ}

theorem mem_good {p : Equiv.Perm ι} :
    p ∈ good v F R ↔ ∀ i, p i ≠ i → v i ∉ R ∧ F (v i) = v (p i) := by
  classical
  simp only [good, mem_filter, mem_univ, true_and]

theorem distinguish (hv : Function.Injective v) : Set.InjOn (labels v) (good v F R) := by
  intro p hp q hq he
  ext i
  have h : p i ≠ i ↔ q i ≠ i := by rw [← mem_labels hv, ← mem_labels hv, he]
  by_cases hpi : p i = i
  · exact hpi.trans (of_not_not (mt h.mpr (not_not.mpr hpi))).symm
  exact hv (((mem_good.mp hp i hpi).2).symm.trans (mem_good.mp hq i (h.mp hpi)).2)

def stable (F : ℕ → ℕ) (E : Finset ℕ) := E.powerset.filter fun S => S.image F = S

theorem to_set (hv : Function.Injective v) (hF : ∀ i j, F (v i) = v j → v i ∈ E)
    {p : Equiv.Perm ι} (hp : p ∈ good v F R) :
    labels v p ∈ stable F (E \ R) := by
  have move (i : ι) (hi : p i ≠ i) : v i ∉ R ∧ F (v i) = v (p i) := mem_good.mp hp i hi
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := move i (mem_filter.mp hi).2
    exact mem_sdiff.mpr ⟨hF i _ h₂, h₁⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hm := (mem_filter.mp hi).2
    rw [(move i hm).2, mem_labels hv]
    exact fun h => hm (p.injective h)
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, rfl⟩ := p.surjective i
    have hj : p j ≠ j := fun h => (mem_filter.mp hi).2 (congrArg p h)
    exact mem_image.mpr ⟨v j, (mem_labels hv j p).mpr hj, (move j hj).2⟩

theorem from_set (hv : Function.Injective v) (he : ∀ x ∈ E, ∃ i, v i = x)
    (hf : ∀ i, F (v i) ≠ v i) {S : Finset ℕ} (h : S ∈ stable F (E \ R)) :
    ∃ p ∈ good v F R, labels v p = S := by
  obtain ⟨h₀, h₁⟩ := mem_filter.mp h
  have hs := mem_powerset.mp h₀
  have hv' (x) (hx : x ∈ S) := he x (mem_sdiff.mp (hs hx)).1
  have hx (i) : ∃ j, v j = if v i ∈ S then F (v i) else v i := by
    split
    · rename_i hi
      exact hv' _ (h₁ ▸ mem_image_of_mem F hi)
    exact ⟨i, rfl⟩
  choose p hp using hx
  have onto : Function.Surjective p := by
    intro i
    by_cases hi : v i ∈ S
    · obtain ⟨x, hx', eq⟩ := mem_image.mp (show v i ∈ S.image F by rwa [h₁])
      obtain ⟨j, rfl⟩ := hv' x hx'
      exact ⟨j, hv (by rw [hp, ite_eq_left hx', eq])⟩
    exact ⟨i, hv (by rw [hp, ite_eq_right hi])⟩
  let q : Equiv.Perm ι := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  have hm (i) : q i ≠ i ↔ v i ∈ S := by
    change p i ≠ i ↔ _
    constructor
    · exact fun hpi => by
        by_contra hi
        exact hpi (hv (by rw [hp, ite_eq_right hi]))
    · intro hi hpi
      have hpi' := hp i
      rw [ite_eq_left hi, hpi] at hpi'
      exact hf i hpi'.symm
  refine ⟨q, mem_good.mpr (fun i hi => ?_), ?_⟩
  · have ht := (hm i).mp hi
    exact ⟨(mem_sdiff.mp (hs ht)).2, (by change _ = v (p i); rw [hp, ite_eq_left ht])⟩
  · ext x
    constructor
    · intro hx'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
      exact (hm i).mp (mem_filter.mp hi).2
    · intro hx'
      obtain ⟨i, rfl⟩ := hv' x hx'
      exact (mem_labels hv _ _).mpr ((hm i).mpr hx')

def edge (v : ι → ℕ) (F : ℕ → ℕ) (z : ℝ) (R A : Finset ℕ) : Matrix ι ι ℝ :=
  fun i j => if v i ∉ R ∧ F (v i) = v j then (if v i ∈ A then -z else z) else 0

def coeff (v : ι → ℕ) (z : ℝ) (p : Equiv.Perm ι) : ℝ :=
  ((Equiv.Perm.sign p : ℤ) : ℝ) * (-z) ^ (labels v p).card

theorem coeff_sq (v : ι → ℕ) (z : ℝ) (p : Equiv.Perm ι) :
    coeff v z p ^ 2 = z ^ (2 * (labels v p).card) := by
  have h : ((Equiv.Perm.sign p : ℤ) : ℝ) ^ 2 = 1 := by
    have h' : (Equiv.Perm.sign p : ℤ) * (Equiv.Perm.sign p : ℤ) = 1 :=
      congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self _)
    rw [sq]
    exact_mod_cast h'
  unfold coeff
  rw [mul_pow, h, one_mul, ← pow_mul, mul_comm, pow_mul, neg_sq, pow_mul]

theorem expansion (hv : Function.Injective v) (hf : ∀ i, F (v i) ≠ v i)
    (z : ℝ) (R A : Finset ℕ) :
    (1 - edge v F z R A).det =
      ∑ p ∈ good v F R, coeff v z p * ch (labels v p) A := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  rw [← sum_subset (show good v F R ⊆ univ from subset_univ _) (f :=
    fun p => ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ i, (1 - edge v F z R A) i (p i)) ?_]
  · refine sum_congr rfl fun p hp => ?_
    rw [coeff, mul_assoc, swap]
    congr 1
    rw [ch, ← prod_const, ← prod_mul_distrib, labels, prod_image hv.injOn, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, edge]
    by_cases hi : p i = i
    · simp [hi, hf i]
    · simp [hi, Ne.symm hi, (mem_good.mp hp i hi).1, (mem_good.mp hp i hi).2]
      split <;> ring
  · intro p _ hp
    rw [mem_good] at hp
    push Not at hp
    obtain ⟨i, hi, ht⟩ := hp
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ i)
    have hm : ¬ (v i ∉ R ∧ F (v i) = v (p i)) := by tauto
    simp only [Matrix.sub_apply, Matrix.one_apply, edge, ite_eq_right hm,
      ite_eq_right (Ne.symm hi), sub_zero]

theorem mean_square (hv : Function.Injective v) (he : ∀ x ∈ E, ∃ i, v i = x)
    (hF : ∀ i j, F (v i) = v j → v i ∈ E) (hf : ∀ i, F (v i) ≠ v i)
    (z : ℝ) (R : Finset ℕ) :
    (∑ A ∈ E.powerset, (1 - edge v F z R A).det ^ 2) =
      (2 : ℝ)^E.card * ∑ S ∈ stable F (E \ R), z ^ (2 * S.card) := by
  simp_rw [expansion hv hf]
  have hi := distinguish (R := R) (F := F) hv
  rw [parseval _ _ _ _ (fun i hi' =>
    (mem_powerset.mp (mem_filter.mp (to_set hv hF hi')).1).trans sdiff_subset) hi]
  congr 1
  refine sum_bij (fun p _ => labels v p) (fun _ hp => to_set hv hF hp)
    (fun _ hp _ hq h => hi hp hq h) (by
      intro S hs
      obtain ⟨p, hp, eq⟩ := from_set hv he hf hs
      exact ⟨p, hp, eq⟩) ?_
  exact fun p _ => coeff_sq _ _ p

theorem deletion (F : ℕ → ℕ) (E : Finset ℕ) (r : ℕ) (g : Finset ℕ → ℝ) :
    ∑ R ∈ E.powersetCard r, ∑ S ∈ stable F (E \ R), g S =
    ∑ S ∈ stable F E, (Nat.choose (E.card - S.card) r : ℝ) * g S := by
  have h (R : Finset ℕ) :
      stable F (E \ R) = (stable F E).filter fun S => Disjoint S R := by
    ext S
    simp only [stable, mem_filter, mem_powerset, subset_sdiff]
    tauto
  simp_rw [h, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  have ht : S ⊆ E := mem_powerset.mp (mem_filter.mp hs).1
  have hu : ((E.powersetCard r).filter fun R => Disjoint S R) = (E \ S).powersetCard r := by
    ext R
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm (a := S)]
    tauto
  rw [← sum_filter, hu, sum_const, nsmul_eq_mul, card_powersetCard, card_sdiff_of_subset ht]

theorem identity (hv : Function.Injective v) (he : ∀ x ∈ E, ∃ i, v i = x)
    (hF : ∀ i j, F (v i) = v j → v i ∈ E) (hf : ∀ i, F (v i) ≠ v i)
    (z : ℝ) (r : ℕ) :
    (∑ R ∈ E.powersetCard r, ∑ A ∈ E.powerset, (1 - edge v F z R A).det ^ 2) =
      (2 : ℝ)^E.card * ∑ S ∈ stable F E,
        (Nat.choose (E.card - S.card) r : ℝ) * z ^ (2 * S.card) := by
  simp_rw [mean_square hv he hF hf]
  rw [← mul_sum, deletion]


theorem card_edges (n : ℕ) :
    ((Icc 3 (6*n+2)).filter (fun x : ℕ =>
      (if x % 2 = 0 then x/2 else (3*x+1)/2) ≤ 6*n+2)).card = 5*n := by
  let f : ℕ → ℕ := fun i => 4*n+3+2*i
  have hf : Function.Injective f := by
    intro i j hh
    unfold f at hh
    omega
  have hs : (range n).image f ⊆ Icc 3 (6*n+2) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_Icc]
    unfold f
    omega
  have h : (Icc 3 (6*n+2)).filter (fun x : ℕ =>
      (if x % 2 = 0 then x/2 else (3*x+1)/2) ≤ 6*n+2) =
      Icc 3 (6*n+2) \ (range n).image f := by
    ext x
    simp only [mem_filter, mem_Icc, mem_sdiff, mem_image, mem_range, f]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨hx, ?_⟩
      rintro ⟨i, hi, rfl⟩
      split at hy <;> omega
    · rintro ⟨hx, hy⟩
      refine ⟨hx, ?_⟩
      split
      · omega
      by_contra h'
      exact hy ⟨(x-(4*n+3))/2, by omega, by omega⟩
  rw [h, card_sdiff_of_subset hs, card_image_of_injective _ hf, card_range, Nat.card_Icc]
  omega

end GraphDeletion

theorem Conjectures.Collatz.TraceSignedDeletion : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); ∀ n r : ℕ, r ≤ 5*n → ∀ z : ℝ,
    let M : Finset ℕ → Finset ℕ → Matrix (Fin (6*n)) (Fin (6*n)) ℝ :=
      fun R A i j => if i.val + 3 ∉ R ∧ T (i.val + 3) = j.val + 3 then
       (if i.val + 3 ∈ A then -z else z) else 0
    (∑ R ∈ (E n).powersetCard r, ∑ A ∈ (E n).powerset,
        (Matrix.det (1 - M R A))^2) =
      (2 : ℝ) ^ (5*n) * ∑ S ∈ I n, (Nat.choose (5*n-S.card) r : ℝ) * z^(2*S.card))) := by
  intro T V E I n r _ z M
  let v : Fin (6*n) → ℕ := fun i => i.val + 3
  have hv : Function.Injective v := fun i j h => Fin.ext (Nat.add_right_cancel h)
  have he : ∀ x ∈ E n, ∃ i, v i = x := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    exact ⟨⟨x-3, by omega⟩, Nat.sub_add_cancel hx'.1⟩
  have hF : ∀ i j, T (v i) = v j → v i ∈ E n := by
    intro i j h
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩
    · unfold v
      omega
    rw [h]
    unfold v
    omega
  have hf : ∀ i, T (v i) ≠ v i := by
    intro i
    dsimp [T, v]
    split <;> omega
  have hc : (E n).card = 5*n := GraphDeletion.card_edges n
  have h := GraphDeletion.identity hv he hF hf z r
  rw [hc] at h
  exact h
