import Conjectures.Collatz.ReturnDouble
import Conjectures.Collatz.ReturnLayer
import Conjectures.Collatz.ReturnInfinite
import Conjectures.Collatz.ReturnBand

open Finset

/- The estimate holds for every exponent e, with the same offset D.
Taking e = D gives the uniform factor needed on high layers. -/
private lemma rv_amp (m D : ℕ) (h : D ≤ m) (e : ℕ) :
    (e+2)*(m+D)^e ≤ 2*(2*m+D)^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have step : (e+1+2)*(m+D) ≤ (e+2)*(2*m+D) := by nlinarith
    calc
      _ = (e+1+2)*(m+D)*(m+D)^e := by rw [pow_succ];ring
      _ ≤ (e+2)*(2*m+D)*(m+D)^e := Nat.mul_le_mul_right _ step
      _ = (e+2)*(m+D)^e*(2*m+D) := by ring
      _ ≤ 2*(2*m+D)^e*(2*m+D) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

theorem Conjectures.Collatz.ReturnVanish : (by
  classical
  exact ((¬ (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M)) → (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; ∀ b : ℕ, ∃ L : ℕ, ∀ j : ℕ, L ≤ j → b * A j j < 1 + A (2 * j) j))) := by
  classical
  intro h T U P Y I A b
  let D := 4*b+1
  let q := 2*3^(D-1)
  have hd : 0 < D := by omega
  have hq : 0 < q := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have inf : ∃ L : ℕ, ∀ j : ℕ, L ≤ j → (2*D)*(j+1)^D < A j j :=
    Conjectures.Collatz.ReturnInfinite h (2*D) D
  obtain ⟨L,hL⟩ := inf
  refine ⟨max L (D*q),?_⟩
  intro j hj
  let m := j/q
  have hm : D ≤ m := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  let K (x : ℕ) := ((range j).filter fun i => U i x % 2 = 1).card
  let S := (I j).filter fun x => Y j (U j x) = true
  let H := S.filter fun x => ¬ K x < D
  let V := H.image (U j)
  let N (n y : ℕ) := ((I n).filter fun x => U n x = y).card
  have half : A j j ≤ 2 * H.card := by
    let B := S.filter fun x => K x < D
    have part : B.card + H.card = A j j := card_filter_add_card_filter_not (s := S) (fun x => K x < D)
    have small : B.card ≤ D*(j+1)^D := by
      have mapK : Set.MapsTo K (B : Set ℕ) (range D) :=
        fun x hx => mem_range.mpr (mem_filter.mp (show x ∈ B from hx)).2
      rw [card_eq_sum_card_fiberwise mapK]
      calc
        _ ≤ ∑ _k ∈ range D, (j+1)^D := by
          apply sum_le_sum
          intro k hk
          have layer : ((I j).filter fun x => K x = k).card = j.choose k :=
            Conjectures.Collatz.ReturnLayer j k
          have sub : B ⊆ I j := (filter_subset _ _).trans (filter_subset _ _)
          exact (card_le_card (filter_subset_filter _ sub)).trans
            (layer.le.trans ((Nat.choose_le_pow j k).trans
              ((Nat.pow_le_pow_left (Nat.le_succ j) k).trans
                (Nat.pow_le_pow_right (by omega) (mem_range.mp hk).le))))
        _ = _ := by simp
    have big := hL j (by omega)
    rw [mul_assoc] at big
    omega
  have expand (y : ℕ) (hy : y ∈ V) : 2*b*N j y ≤ N (2*j) y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hk⟩ := mem_filter.mp hx
    have hi : x ∈ I j := (mem_filter.mp hs).1
    have band : (K x = 0 ∧ U j x = 1) ∨
        (0 < K x ∧ 3^(K x) < U j x ∧ U j x < 2*3^(K x) ∧ U j x % 3 ≠ 0) :=
      Conjectures.Collatz.ReturnBand j x hi
    rcases band with ⟨he,_⟩ | ⟨_,h1,h2,h3⟩
    · exact (hk (he.symm ▸ hd)).elim
    have dbl : (2*m+D)^D * N j (U j x) ≤ (m+D)^D * N (2*j) (U j x) :=
      Conjectures.Collatz.ReturnDouble j D (K x) (U j x) hd (le_of_not_gt hk) h1 h2 h3
    have factor : 2*b*(m+D)^D ≤ (2*m+D)^D := by
      have aux := rv_amp m D hm D
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      rw [← mul_assoc]
      exact (Nat.mul_le_mul_right _ (show 2*(2*b) ≤ D+2 by omega)).trans aux
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (m+D)^D by positivity)
    rw [← mul_assoc, mul_comm _ (2*b)]
    exact (Nat.mul_le_mul_right _ factor).trans dbl
  have cover : H.card ≤ ∑ y ∈ V, N j y := by
    rw [card_eq_sum_card_image (U j) H]
    apply sum_le_sum
    intro y _
    have sub : H ⊆ I j := (filter_subset _ _).trans (filter_subset _ _)
    exact card_le_card (filter_subset_filter _ sub)
  have upper : (∑ y ∈ V, N (2*j) y) ≤ A (2*j) j := by
    unfold N
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro z hz
    obtain ⟨hi,hy⟩ := mem_filter.mp hz
    obtain ⟨x,hx,eq⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨hi,?_⟩
    rw [← eq]
    exact (mem_filter.mp (mem_filter.mp hx).1).2
  have total : b*A j j ≤ A (2*j) j := by
    calc
      _ ≤ b*(2*H.card) := Nat.mul_le_mul_left _ half
      _ = 2*b*H.card := by ring
      _ ≤ 2*b*(∑ y ∈ V, N j y) := Nat.mul_le_mul_left _ cover
      _ ≤ ∑ y ∈ V, N (2*j) y := by rw [mul_sum]; exact sum_le_sum expand
      _ ≤ _ := upper
  omega
