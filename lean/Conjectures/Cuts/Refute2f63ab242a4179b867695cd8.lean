import Mathlib

theorem Conjectures.Cuts.Refute2f63ab242a4179b867695cd8 : ¬ (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
∀ B : Finset ℕ,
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
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
∀ f t i : ℝ, opt E f t i → ∀ w, valid w →
let K := E.filter fun x => w x = 1
(val w = f ↔ ∃ a : ℕ → ℝ, (∀ x ∈ K, 0 ≤ a x) ∧ (∑ x ∈ K, a x) = f ∧
 (∀ u, valid u → val u ≤ ∑ x ∈ K, a x * u x)) ∧
 (val w = f → i < t → 2 ≤ K.card)) := by
  classical
  intro H
  let P : Finset ℕ := {0,2,5}
  let Q : Finset ℕ := {8,10,13}
  let E : Finset ℕ := {1,3,4,6,7,9,12}
  let W : Finset ℕ := {1,3,6,7,9,12}
  let V : Finset ℕ := {4,6,9}
  let B : Finset ℕ := {1}
  let M := fun (d x : ℕ) =>
    ((P.filter fun p => Nat.dist p x = d).card:ℝ) - ((Q.filter fun p => Nat.dist p x = d).card:ℝ)
  let J := Finset.Icc 1 13
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun U : Finset ℕ => U ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ U, M d x = 0
  let family := E.powerset.filter fun U => U.Nonempty ∧ legal U
  let chi := fun (U : Finset ℕ) (x : ℕ) => if x ∈ U then (1:ℝ) else 0
  have leg (U : Finset ℕ) (h : U ⊆ E)
      (hu : ∀ d ∈ J, (∑ x ∈ U, (P.filter fun p => Nat.dist p x = d).card) =
        ∑ x ∈ U, (Q.filter fun p => Nat.dist p x = d).card) : legal U := by
    refine ⟨h,fun d hd => ?_⟩
    unfold M
    rw [Finset.sum_sub_distrib,sub_eq_zero]
    exact_mod_cast hu d hd
  have lw : legal W := leg W (by simp only [P,Q,E,W,V,B,J] <;> decide) (by simp only [P,Q,E,W,V,B,J] <;> decide)
  have lv : legal V := leg V (by simp only [P,Q,E,W,V,B,J] <;> decide) (by simp only [P,Q,E,W,V,B,J] <;> decide)
  have ok (U) (l : legal U) : valid (chi U) := by
    refine ⟨fun x _ => by unfold chi; split <;> norm_num,fun d hd => ?_⟩
    simp only [chi,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    have e : E.filter (fun x => x ∈ U) = U := by
      ext x
      exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hx => l.1 hx))
    rw [e]; exact l.2 d hd
  have h1 : 1 ∈ E := by simp only [P,Q,E,W,V,B,J] <;> decide
  have hW : W ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr lw.1, by simp only [P,Q,E,W,V,B,J] <;> decide,lw⟩
  have eb : E ∩ B = {1} := by simp only [P,Q,E,W,V,B,J] <;> decide
  have wb : W ∩ B = {1} := by simp only [P,Q,E,W,V,B,J] <;> decide
  have cb (U : Finset ℕ) : ((U ∩ B).card:ℝ) = if 1 ∈ U then 1 else 0 := by
    by_cases h : 1 ∈ U <;> simp [B,Finset.inter_singleton,h]
  let z := fun U : Finset ℕ => if W = U then (1:ℝ) else 0
  have hz (x : ℕ) : (∑ U ∈ family, if x ∈ U then z U else 0) ≤ 1 := by
    have e : ∑ U ∈ family, z U = 1 := by simp [z,hW]
    refine le_trans (Finset.sum_le_sum ?_) e.le
    intro U _
    split
    · exact le_rfl
    · unfold z; split <;> norm_num
  have eq : ∑ U ∈ family, z U * ((U ∩ B).card:ℝ) = 1 := by
    simp only [z,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,if_pos hW,wb,Finset.card_singleton,Nat.cast_one]
  have hs (u : ℕ → ℝ) (hu : valid u) : (∑ x ∈ E ∩ B, u x) ≤ 1 := by
    rw [eb,Finset.sum_singleton]; exact (hu.1 1 h1).2
  have hwv : (∑ x ∈ E ∩ B, chi W x) = 1 := by rw [eb,Finset.sum_singleton];simp [chi,W]
  have up (r : Finset ℕ → ℝ) (hr : ∀ x ∈ E, (∑ U ∈ family, if x ∈ U then r U else 0) ≤ 1) :
      (∑ U ∈ family, r U * ((U ∩ B).card:ℝ)) ≤ 1 := by
    simp only [cb,mul_ite,mul_one,mul_zero]
    exact hr 1 h1
  have maxc (U : Finset ℕ) : ((U ∩ B).card:ℝ) ≤ 1 := by rw [cb]; split <;> norm_num
  have ev := H 13 P Q E (by simp only [P,Q,E,W,V,B,J] <;> decide) (by simp only [P,Q,E,W,V,B,J] <;> decide) (by simp only [P,Q,E,W,V,B,J] <;> decide)
    (by simp only [P,Q,E,W,V,B,J] <;> decide) (by simp only [P,Q,E,W,V,B,J] <;> decide) B 1 1 1
    ⟨⟨chi W,ok W lw,hwv⟩, hs, ⟨z,⟨fun U _ => by unfold z; split <;> norm_num, fun x _ => hz x⟩,eq⟩,
     fun r hr => up r hr.2, ⟨W,lw,by rw [wb];simp⟩,fun U _ => maxc U⟩ (chi V) (ok V lv)
  let K := E.filter fun x => chi V x = 1
  have h9 : 9 ∈ K := by simp [K,E,V,chi]
  let a := fun x : ℕ => if 9 = x then (1:ℝ) else 0
  have hc : ∀ u, valid u → (∑ x ∈ E ∩ B, u x) ≤ ∑ x ∈ K, a x * u x := by
    intro u hu
    rw [eb,Finset.sum_singleton]
    simp only [a,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,if_pos h9]
    have ed := hu.2 9 (by simp only [P,Q,E,W,V,B,J] <;> decide)
    have h4 := (hu.1 4 (by simp only [P,Q,E,W,V,B,J] <;> decide)).1
    have vals (x p q : ℕ) (h : (P.filter fun z => Nat.dist z x = 9).card = p ∧
        (Q.filter fun z => Nat.dist z x = 9).card = q) : M 9 x = (p:ℝ) - q := by
      unfold M; rw [h.1,h.2]
    norm_num [E,Finset.sum_insert] at ed
    rw [vals 1 0 1 (by unfold P Q; decide),
        vals 3 0 0 (by unfold P Q; decide),
        vals 4 0 1 (by unfold P Q; decide),
        vals 6 0 0 (by unfold P Q; decide),
        vals 7 0 0 (by unfold P Q; decide),
        vals 9 1 0 (by unfold P Q; decide),
        vals 12 0 0 (by unfold P Q; decide)] at ed
    norm_num at ed
    linarith
  have e : (∑ x ∈ E ∩ B, chi V x) = 1 :=
    ev.1.mpr ⟨a, fun x _ => by unfold a; split <;> norm_num,by change (∑ x ∈ K, a x) = 1; unfold a; rw [Finset.sum_ite_eq,if_pos h9], hc⟩
  rw [eb,Finset.sum_singleton] at e
  norm_num [chi,V] at e
