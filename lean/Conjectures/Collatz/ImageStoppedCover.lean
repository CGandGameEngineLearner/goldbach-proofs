import Mathlib
import Conjectures.Collatz.ImageFirstDrop

open Finset
namespace StopMesh

private lemma transversal {α β : Type} [DecidableEq α] [DecidableEq β]
    [Nonempty α] (s : Finset α) (f : α → β) :
    ∃ x ⊆ s, Set.InjOn f (↑x : Set α) ∧ (s.image f).card = x.card := by
  classical
  choose! rep hr using fun b (hb : b ∈ s.image f) => mem_image.mp hb
  let v := s.image f
  refine ⟨v.image rep,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact (hr b hb).1
  · intro x hx y hy e
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact congrArg rep ((hr b hb).2.symm.trans (e.trans (hr c hc).2))
  · symm
    apply card_image_of_injOn
    intro b hb c hc e
    exact (hr b hb).2.symm.trans ((congrArg f e).trans (hr c hc).2)

private lemma certificate {α : Type} [DecidableEq α] (X : Finset α) (A : ℕ)
    (d : ℕ → α → ℝ) (μ : α → ℝ) (z a W H : ℝ) (pz : 0 < z) (pa : 0 < a)
    (start : ∀ x, z ≤ d 0 x) (nn : ∀ x, 0 ≤ μ x) (test : ∑ x ∈ X, μ x ^ a ≤ W)
    (attain : ∀ x, ∃ j ≤ A, μ x = d j x)
    (price : ∀ j ∈ Icc 1 A, ∀ Y ⊆ X,
      (∀ x ∈ Y, d j x < z ∧ ∀ i < j, z ≤ d i x) → (Y.card:ℝ) ≤ H) :
    (X.card : ℝ) ≤ W/z^a + A*H := by
  classical
  let B := X.filter (fun x => z ≤ μ x)
  let Y := fun j => X.filter (fun x => d j x < z ∧ ∀ i < j, z ≤ d i x)
  have b : (B.card:ℝ) ≤ W/z^a := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = ∑ _x ∈ B, z^a := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, μ x ^ a := sum_le_sum fun x hx =>
        Real.rpow_le_rpow pz.le (mem_filter.mp hx).2 pa.le
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
        Real.rpow_nonneg (nn x) _).trans test
  have sub : X ⊆ B ∪ (Icc 1 A).biUnion Y := by
    intro x hx
    by_cases t : z ≤ μ x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,t⟩)
    obtain ⟨j,hj,ej⟩ := attain x
    have e : ∃ i, d i x < z := ⟨j,ej ▸ lt_of_not_ge t⟩
    have small : Nat.find e ≤ A := (Nat.find_min' e (ej ▸ lt_of_not_ge t : d j x < z)).trans hj
    have pos : Nat.find e ≠ 0 := fun h => by
      have a := Nat.find_spec e
      rw [h] at a
      exact a.not_ge (start _)
    exact mem_union_right _ (mem_biUnion.mpr ⟨Nat.find e,mem_Icc.mpr ⟨by omega,small⟩,
      mem_filter.mpr ⟨hx,Nat.find_spec e,fun i hi => le_of_not_gt (Nat.find_min e hi)⟩⟩)
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have l : (X.card:ℝ) ≤ B.card + ∑ i ∈ Icc 1 A, ((Y i).card : ℝ) := by exact_mod_cast bound
  refine l.trans (add_le_add b ?_)
  simpa using sum_le_sum (s := Icc 1 A) fun i hi =>
    price i hi (Y i) (filter_subset _ _) fun x hx => (mem_filter.mp hx).2

end StopMesh

theorem Conjectures.Collatz.ImageStoppedCover : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V t x, J t x); let I : ℕ → ℕ → Finset ℕ := fun n b => Finset.Ico b (b + 2 ^ n); let N : ℕ → ℕ → ℕ → ℝ := fun t n b => (((I n b).image (P t)).card : ℝ); let d : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ J j x / 2 ^ j; let μ : ℕ → ℕ → ℝ := fun A x => (Finset.range (A + 1)).inf' (by simp) (fun j => d j x); ∀ n b t A m : ℕ, A ≤ t → ∀ z a W H : ℝ, 0 < z → z ≤ 1 → 0 < a → 0 ≤ H → z * (2 : ℝ) ^ n + (A : ℝ) / 3 + 1 ≤ (2 : ℝ) ^ m → (∀ X ⊆ I n b, Set.InjOn (P t) (↑X : Set ℕ) → (∑ x ∈ X, (μ A x) ^ a) ≤ W) → (∀ j ∈ Finset.Icc 1 A, ∀ c : ℕ, N (t - j) m c ≤ H) → N t n b ≤ W / z ^ a + A * H)) := by
  classical
  intro T V J P I N d μ n b t A m le z a W H pz z1 pa hn width cost suffix
  have step (i x) : J (i+1) x = J i x + if V i x % 2 = 1 then 1 else 0 := by
    simp [J,range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
    · simp
  have split (j i x) :
      V (j+i) x = V i (V j x) ∧ J (j+i) x = J j x + J i (V j x) := by
    induction i with
    | zero => refine ⟨rfl,by simp [J]⟩
    | succ i ih =>
      rw [← Nat.add_assoc, step, step,ih.2,ih.1,Nat.add_assoc (J j x)]
      exact ⟨congrArg T ih.1,rfl⟩
  have reach (x) : ∃ j ≤ A, μ A x = d j x := by
    obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' (s := range (A+1)) (by simp) (fun i => d i x)
    exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), e⟩
  have pos (i x) : 0 < d i x := by unfold d; positivity
  obtain ⟨X,sx,inj,card⟩ := StopMesh.transversal (I n b) (P t)
  unfold N
  rw [card]
  refine StopMesh.certificate X A d (μ A) z a W H pz pa (fun x => by simpa [d,J] using z1)
    (fun x => by obtain ⟨j,_,e⟩ := reach x; rw [e];exact (pos _ _).le)
    (cost X sx inj) reach ?_
  intro j hj Y sy hit
  have small := (mem_Icc.mp hj).2
  rcases Y.eq_empty_or_nonempty with e|ne
  · simpa [e] using hn
  obtain ⟨x,hx⟩ := ne
  let c := ⌊d j x*b⌋₊
  have common (y) (hy : y ∈ Y) : J j y = J j x :=
    (Conjectures.Collatz.ImageFirstDrop z pz z1 j y x (hit _ hy) (hit _ hx)).1
  have mem (y) (hy : y ∈ Y) : V j y ∈ I m c := by
    obtain ⟨_,_,lo,upper⟩ := Conjectures.Collatz.ImageFirstDrop z pz z1 j y x (hit _ hy) (hit _ hx)
    have eq : d j y = d j x := by unfold d;rw [common y hy]
    change d j y * y ≤ (V j y : ℝ) at lo
    change (V j y : ℝ) ≤ d j y * y + (j:ℝ) / 3 at upper
    rw [eq] at lo upper
    obtain ⟨yl,yu⟩ := mem_Ico.mp (sx (sy hy))
    have yl' : (b:ℝ) ≤ y := by exact_mod_cast yl
    have yu' : (y:ℝ) ≤ b + (2:ℝ)^n := by exact_mod_cast yu.le
    have f : (c:ℝ) ≤ d j x * b := Nat.floor_le (mul_nonneg (pos _ _).le (by positivity))
    have g : d j x * b < (c:ℝ) + 1 := Nat.lt_floor_add_one _
    have u := mul_le_mul_of_nonneg_left yu' (pos j x).le
    have v := mul_le_mul_of_nonneg_right (hit x hx).1.le (by positivity : (0:ℝ) ≤ 2^n)
    have ja : (j:ℝ) ≤ A := by exact_mod_cast small
    apply mem_Ico.mpr
    constructor
    · exact_mod_cast f.trans ((mul_le_mul_of_nonneg_left yl' (pos _ _).le).trans lo)
    · have a : (V j y:ℝ) < c + (2:ℝ)^m := by linarith only [upper,u,v,width,ja,g]
      exact_mod_cast a
  let f := fun y => P (t-j) (V j y)
  have fi : Set.InjOn f Y := by
    intro u hu v hv e
    apply inj (sy hu) (sy hv)
    have join (y) (hy : y ∈ Y) :
        P t y = ((f y).1,J j x + (f y).2) := by
      have q := split j (t-j) y
      rw [Nat.add_sub_of_le (small.trans le),common y hy] at q
      exact Prod.ext q.1 q.2
    rw [join u hu,join v hv,e]
  have cmp := card_le_card_of_injOn f (t := (I m c).image (P (t-j)))
    (fun y hy => mem_image_of_mem _ (mem y hy)) fi
  exact (Nat.cast_le.mpr cmp).trans (suffix j hj c)
