import Mathlib

namespace EntropyFiber
open Finset
variable {n k : ℕ}
abbrev Ω (n k : ℕ) := Fin n → Fin k
def cell (S : Finset (Fin n)) (x : Ω n k) :=
  univ.filter (fun y : Ω n k => ∀ i ∈ S, y i = x i)
noncomputable def mass (p : Ω n k → ℝ) (S : Finset (Fin n)) (x : Ω n k) :=
  ∑ y ∈ cell S x, p y
lemma mem (S : Finset (Fin n)) (x y : Ω n k) :
    y ∈ cell S x ↔ ∀ i ∈ S, y i = x i := by simp [cell]
lemma flip (p c : Ω n k → ℝ) (T : Finset (Fin n)) (R : Finset (Ω n k)) :
    ∑ x ∈ R, c x * mass p T x =
    ∑ z, p z * ∑ x ∈ R ∩ cell T z, c x := by
  simp only [mass,cell, Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [show R ∩ univ.filter (fun x : Ω n k => ∀ i ∈ T, x i = z i) =
    R.filter (fun x => ∀ i ∈ T, z i = x i) by ext t; simp [eq_comm]]
  rw [Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp [mul_comm]

variable (p : Ω n k → ℝ) (h : ∀ x, 0 ≤ p x)
include h
lemma nonneg (T : Finset (Fin n)) (x : Ω n k) : 0 ≤ mass p T x :=
  sum_nonneg fun y _ => h y
lemma positive (T : Finset (Fin n)) (x : Ω n k) (hp : 0 < p x) : 0 < mass p T x :=
  hp.trans_le (single_le_sum (f := p) (fun y _ => h y) ((mem T x x).mpr fun _ _ => rfl))
lemma localBound (S T : Finset (Fin n)) (y : Ω n k) :
    ∑ x ∈ cell S y, (p x / mass p (S ∪ T) x) * mass p T x ≤ mass p (S ∩ T) y := by
  rw [flip]
  unfold mass
  conv_rhs => unfold cell; rw [sum_filter]
  apply Finset.sum_le_sum
  intro z _
  let F := cell S y ∩ cell T z
  by_cases e : F.Nonempty
  · have hm (x : Ω n k) (hx : x ∈ F) : cell (S ∪ T) x = F := by
      obtain ⟨hy,hz⟩ := Finset.mem_inter.mp hx
      ext w
      rw [mem]
      change _ ↔ w ∈ cell S y ∩ cell T z
      rw [mem_inter,mem,mem]
      have hy' := (mem S y x).mp hy
      have hz' := (mem T z x).mp hz
      constructor
      · intro a
        exact ⟨fun i hi => (a i (mem_union_left _ hi)).trans (hy' i hi),
          fun i hi => (a i (mem_union_right _ hi)).trans (hz' i hi)⟩
      · rintro ⟨a,b⟩ i hi
        rcases mem_union.mp hi with u|u
        · exact (a i u).trans (hy' i u).symm
        · exact (b i u).trans (hz' i u).symm
    obtain ⟨x,hx⟩ := e
    obtain ⟨hy,hz⟩ := Finset.mem_inter.mp hx
    have hz' : ∀ i ∈ S ∩ T, z i = y i := by
      intro i hi
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
      exact ((mem T z x).mp hz i b).symm.trans ((mem S y x).mp hy i a)
    rw [ite_eq_left hz']
    apply mul_le_of_le_one_right (h z)
    change (∑ x ∈ F, p x / ∑ u ∈ cell (S ∪ T) x, p u) ≤ 1
    refine le_trans (le_of_eq (sum_congr (s₂ := F) (g := fun x => p x / ∑ u ∈ F, p u) rfl ?_)) ?_
    · intro u hu;rw [hm u hu]
    rw [← Finset.sum_div]
    by_cases zero : ∑ u ∈ F, p u = 0
    · simp [zero]
    · exact le_of_eq (div_self zero)
  · have he : cell S y ∩ cell T z = ∅ := Finset.not_nonempty_iff_eq_empty.mp e
    rw [he]
    simp only [sum_empty,mul_zero]
    split
    · exact h z
    · exact le_rfl

lemma normalize (S T : Finset (Fin n)) :
    ∑ x, (p x / mass p (S ∪ T) x * mass p T x / mass p (S ∩ T) x) * mass p S x ≤ ∑ x, p x := by
  rw [flip]
  simp only [univ_inter]
  refine Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (h y) ?_
  have he (x : Ω n k) (hx : x ∈ cell S y) : mass p (S ∩ T) x = mass p (S ∩ T) y := by
    have e : cell (S ∩ T) x = cell (S ∩ T) y := by
      ext z
      rw [mem,mem]
      exact forall_congr' fun i => forall_congr' fun hi => by rw [(mem S y x).mp hx i (mem_inter.mp hi).1]
    unfold mass
    rw [e]
  have eq := sum_congr (s₁ := cell S y) (s₂ := cell S y)
    (f := fun x => p x / mass p (S ∪ T) x * mass p T x / mass p (S ∩ T) x)
    (g := fun x => p x / mass p (S ∪ T) x * mass p T x / mass p (S ∩ T) y)
    rfl (fun x hx => by rw [he x hx])
  rw [eq,← sum_div]
  rcases (nonneg p h (S ∩ T) y).eq_or_lt with a|a
  · simp [← a]
  · exact (div_le_iff₀ a).mpr (by rw [one_mul];exact localBound p h S T y)

lemma term (S T : Finset (Fin n)) (x : Ω n k) :
    -(p x * Real.log (mass p (S ∪ T) x)) + -(p x * Real.log (mass p (S ∩ T) x)) -
      (-(p x * Real.log (mass p S x)) + -(p x * Real.log (mass p T x))) ≤
    (p x / mass p (S ∪ T) x * mass p T x / mass p (S ∩ T) x) * mass p S x - p x := by
  rcases (h x).eq_or_lt with e|e
  · simp [← e]
  have a := positive p h S x e
  have b := positive p h T x e
  have c := positive p h (S ∪ T) x e
  have d := positive p h (S ∩ T) x e
  have v := Real.log_le_sub_one_of_pos (div_pos (mul_pos a b) (mul_pos c d))
  rw [Real.log_div (mul_pos a b).ne' (mul_pos c d).ne', Real.log_mul a.ne' b.ne',
    Real.log_mul c.ne' d.ne'] at v
  convert mul_le_mul_of_nonneg_left v (h x) using 1 <;> ring

lemma allRows (S T : Finset (Fin n)) :
    (∑ x, -(p x * Real.log (mass p (S ∪ T) x))) + (∑ x, -(p x * Real.log (mass p (S ∩ T) x))) ≤
    (∑ x, -(p x * Real.log (mass p S x))) + (∑ x, -(p x * Real.log (mass p T x))) := by
  have a := Finset.sum_le_sum (s := Finset.univ) (fun x _ => term p h S T x)
  simp only [sum_sub_distrib,sum_add_distrib] at a
  exact sub_nonpos.mp (a.trans (sub_nonpos.mpr (normalize p h S T)))
end EntropyFiber


theorem Conjectures.InfoInequalities.Submodular : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    ∀ (n k : ℕ) (p : (Fin n → Fin k) → ℝ) (S T : Finset (Fin n)), Dist n k p → H n k p (S ∪ T) + H n k p (S ∩ T) ≤ H n k p S + H n k p T) := by
  classical
  intro H Dist n k p S T hp
  exact EntropyFiber.allRows p hp.1 S T
