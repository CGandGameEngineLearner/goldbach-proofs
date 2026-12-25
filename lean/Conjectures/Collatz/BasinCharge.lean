import Mathlib

open Finset

theorem Conjectures.Collatz.BasinCharge : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let hi : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∃ i : ℕ, i < l ∧ R (X + 1 + j * l + i) t); let lo : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∀ i : ℕ, i < l → R (X + 1 + j * l + i) t); let bad : ℕ → ℕ → ℕ → ℕ → ℕ := fun X l k h => cnt ((k - 1) * l) (fun j => ¬ ∀ i : ℕ, i < 2 * l → Tn h (X + 1 + j + i) = Tn h (X + 1 + j)); ∀ X l k h t : ℕ, 0 < t → 0 < l → t * 2 ^ h ≤ X → l * (hi t X l k - lo t X l k) ≤ l + bad X l k h)) := by
  classical
  intro T U R cnt hi lo bad X l k h t ht hl hx
  have add (x a b : ℕ) : U b (U a x) = U (a+b) x := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg T ih
  have bound (x a : ℕ) : x < (U a x + 1)*2^a := by
    induction a with
    | zero => change x < (x+1)*2^0; simp
    | succ a ih =>
      change x < (T (U a x)+1)*2^(a+1)
      rw [pow_succ,← mul_assoc,mul_right_comm]
      exact lt_of_lt_of_le ih (Nat.mul_le_mul_right _ (by dsimp [T];split <;> omega))
  have pass (x y : ℕ) (lt : X < x) (hit : R x t) (e : U h y = U h x) : R y t := by
    obtain ⟨n,hn⟩ := hit
    have hle : h ≤ n := by
      by_contra! hn'
      have b := bound x n
      rw [hn] at b
      have w : t+1 ≤ t*2 := by omega
      have a := Nat.mul_le_mul_right (2^n) w
      rw [mul_assoc,← pow_succ'] at a
      have c := Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0 < 2) hn')
      exact (lt.trans b).not_ge (a.trans (c.trans hx))
    refine ⟨n,?_⟩
    have ay := add y h (n-h)
    rw [e,add,Nat.add_sub_of_le hle,hn] at ay
    exact ay.symm
  let P (j i : ℕ) := R (X+1+j*l+i) t
  let Q (n : ℕ) (p : ℕ → Prop) := @Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (range n)
  have qmem {n j : ℕ} {p : ℕ → Prop} : j ∈ Q n p ↔ j ∈ range n ∧ p j := by
    letI : DecidablePred p := fun i => Classical.propDecidable (p i)
    exact mem_filter
  let A := Q k fun j => ∃ i < l, P j i
  let B := Q k fun j => ∀ i < l, P j i
  let D := Q ((k-1)*l) fun j =>
    ¬ ∀ i < 2*l, U h (X+1+j+i) = U h (X+1+j)
  have sub : B ⊆ A := by
    intro j hj
    obtain ⟨r,e⟩ := qmem.mp hj
    exact qmem.mpr ⟨r,0,hl,e 0 hl⟩
  change l * (A.card - B.card) ≤ l + D.card
  rw [← card_sdiff_of_subset sub]
  let W := range l ∪ D.image (fun i => i+l)
  have cap : W.card ≤ l + D.card := by
    apply (card_union_le _ _).trans
    rw [card_range]
    exact Nat.add_le_add_left card_image_le _
  apply le_trans _ cap
  rw [← card_range l, ← card_product]
  refine card_le_card_of_injOn (fun p => p.1 + l*p.2) ?_ ?_
  · rintro ⟨i,j⟩ p
    obtain ⟨hi,hj⟩ := mem_product.mp p
    have il := mem_range.mp hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
    obtain ⟨hj',u,hu,hit⟩ := qmem.mp ha
    have jk := mem_range.mp hj'
    apply mem_union.mpr
    cases j with
    | zero => exact Or.inl (by simpa using hi)
    | succ j =>
      right
      refine mem_image.mpr ⟨j*l+i,qmem.mpr ⟨mem_range.mpr ?_,?_⟩,?_⟩
      · have a := Nat.mul_le_mul_right l (show j+1 ≤ k-1 by omega)
        rw [Nat.succ_mul] at a
        omega
      · intro e
        apply hb
        refine qmem.mpr ⟨hj',fun v hv => ?_⟩
        have same (a : ℕ) (ha : a < l) :
            U h (X+1+(j+1)*l+a) = U h (X+1+(j*l+i)) := by
          rw [Nat.succ_mul, show X+1+(j*l+l)+a = X+1+(j*l+i)+(l+a-i) by omega]
          exact e _ (by omega)
        exact pass _ _ (by omega) hit ((same v hv).trans (same u hu).symm)
      · dsimp
        rw [Nat.mul_succ,mul_comm l j]
        omega
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc eq
    have al := mem_range.mp (mem_product.mp ha).1
    have cl := mem_range.mp (mem_product.mp hc).1
    change a+l*b = c+l*d at eq
    have bd := congrArg (fun n => n/l) eq
    rw [Nat.add_mul_div_left _ _ hl,Nat.add_mul_div_left _ _ hl,
        Nat.div_eq_of_lt al,Nat.div_eq_of_lt cl] at bd
    have e : b = d := by omega
    subst d
    exact Prod.ext (by dsimp;omega) rfl
