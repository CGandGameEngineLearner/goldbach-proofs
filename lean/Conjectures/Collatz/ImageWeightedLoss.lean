import Mathlib

theorem Conjectures.Collatz.ImageWeightedLoss : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun h x => (V h x, J h x); ∀ S : Finset ℕ, ∀ w : ℕ → ℝ, (let A : ℕ → Finset (ℕ × ℕ) := fun j => S.image (P j); let m : ℕ → ℕ × ℕ → ℝ := fun j q => ∑ x ∈ S.filter (fun x => P j x = q), w x; let E : ℕ → ℝ := fun j => ∑ q ∈ A j, (m j q) ^ 2; ∀ j : ℕ, E (j + 1) - E j = 2 * ∑ q ∈ (A j).filter (fun q => q.1 % 2 = 1), m j q * m j (3 * q.1 + 1, q.2 + 1)))) := by
  classical
  intro T V J P S w A m E j
  let yq (q : ℕ × ℕ) := (3*q.1+1,q.2+1)
  let C (x y : ℕ) : ℝ := if (P j x).1 % 2 = 1 ∧ P j y = yq (P j x) then w x*w y else 0
  let D (t x y : ℕ) : ℝ := if P t y = P t x then w x*w y else 0
  have liftw (t) (f : ℕ × ℕ → ℝ) :
      ∑ q ∈ A t, m t q*f q = ∑ x ∈ S, w x*f (P t x) := by
    have hp : ∀ x ∈ S, P t x ∈ A t := fun x hx => Finset.mem_image_of_mem _ hx
    rw [← Finset.sum_fiberwise_of_maps_to hp (fun x => w x * f (P t x))]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [m]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  have ed (t) : E t = ∑ x ∈ S, ∑ y ∈ S, D t x y := by
    dsimp only [E]
    simp only [pow_two]
    rw [liftw t (m t)]
    simp only [D,m,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  have co : (∑ q ∈ (A j).filter (fun q => q.1 % 2 = 1), m j q*m j (yq q)) =
      ∑ x ∈ S, ∑ y ∈ S, C x y := by
    rw [Finset.sum_filter]
    simp_rw [show ∀ q, (if q.1 % 2 = 1 then m j q*m j (yq q) else 0) =
       m j q * (if q.1 % 2 = 1 then m j (yq q) else 0) from fun q => by simp [mul_ite]]
    rw [liftw j (fun q => if q.1 % 2 = 1 then m j (yq q) else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (P j x).1 % 2 = 1 <;> simp [hx,C,m,Finset.sum_filter,Finset.mul_sum,mul_ite]
  have st (x) : P (j+1) x = (T (V j x),J j x + if V j x % 2 = 1 then 1 else 0) := by
    change (T (V j x),J (j+1) x) = _
    simp [J, Finset.range_add_one, Finset.filter_insert]
    split <;> simp [*,Finset.mem_filter]
  have step (x y) : D (j+1) x y - D j x y = C x y + C y x := by
    simp only [C,D,st]
    simp only [P,yq,Prod.mk.injEq,T,mul_comm (w y) (w x)]
    split_ifs <;> first | ring1 | exfalso; omega
  change E (j+1) - E j = 2 * ∑ q ∈ (A j).filter (fun q => q.1 % 2 = 1), m j q*m j (yq q)
  erw [ed (j+1),ed j,co,two_mul]
  simp_rw [← Finset.sum_sub_distrib,step,Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_comm (f := C)).symm
