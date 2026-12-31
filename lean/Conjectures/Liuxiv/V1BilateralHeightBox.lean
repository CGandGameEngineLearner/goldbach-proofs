import Conjectures.Liuxiv.V1BilateralHeightBox.Window
namespace BiBox
open Finset
variable {R M I : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I] [DecidableEq I]
    (d : I → ℕ) (c : I → ℕ → R)
def solves (f : (I → ℤ) → M) := ∀ (i : I) (z : I → ℤ),
  f (z + d i • Pi.single i (1 : ℤ)) +
    (∑ j ∈ range (d i), c i j • f (z + j • Pi.single i (1 : ℤ))) = 0

theorem unique (hu : ∀ i, d i ≠ 0 → IsUnit (c i 0)) (f g : (I → ℤ) → M)
    (hf : solves d c f) (hg : solves d c g)
    (he : ∀ t : ∀ i, Fin (d i), f (fun i => (t i).val) = g (fun i => (t i).val)) : f = g := by
  classical
  have aux (S : Finset I) (z : I → ℤ)
      (h : ∀ i, i ∉ S → ∃ j : Fin (d i), z i = j.val) : f z = g z := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      choose t ht using (fun i => h i (by simp))
      rw [show z = fun i => ((t i).val : ℤ) from funext ht]
      exact he t
    | @insert i S hi ih =>
      let v (x : ℤ) := Function.update z i x
      have add (x : ℤ) (m : ℕ) : v x + m • Pi.single i (1 : ℤ) = v (x + m) := by
        funext j
        by_cases e : j = i
        · subst j; simp [v]
        · simp [v,e, Pi.single_eq_of_ne e]
      have gg (w : (I → ℤ) → M) (hw : solves d c w) :
          good (d i) (c i) (fun x => w (v x)) := by
        intro x
        have hw' := hw i (v x)
        simp_rw [add] at hw'
        exact hw'
      have eq (j : Fin (d i)) : f (v j.val) = g (v j.val) := by
        apply ih
        intro k hk
        by_cases e : k = i
        · subst k; exact ⟨j, by simp [v]⟩
        · simpa [v,e] using h k (by simp [e,hk])
      have ev := (line _ _ (hu i) (fun j => g (v j.val))).unique
        ⟨gg f hf,eq⟩ ⟨gg g hg,fun _ => rfl⟩
      simpa [v] using congrFun ev (z i)
  exact funext fun z => aux univ z (by simp)

theorem box (hu : ∀ i, d i ≠ 0 → IsUnit (c i 0)) (b : (∀ i, Fin (d i)) → M) :
    ∃! f : (I → ℤ) → M, solves d c f ∧ ∀ t : ∀ i, Fin (d i), f (fun i => (t i).val) = b t := by
  classical
  choose w hw using fun (i : I) (j : Fin (d i)) =>
    (line _ _ (hu i) (fun k => if k = j then (1 : R) else 0)).exists
  let B := (i : I) → Fin (d i)
  let p (z : I → ℤ) (t : B) := ∏ i, w i (t i) (z i)
  let f (z : I → ℤ) := ∑ t : B, p z t • b t
  have hsol : solves d c f := by
    intro i z
    unfold f
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm (s := range (d i)), ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro t _
    let y := ∏ k ∈ univ.erase i, w k (t k) (z k)
    have fac (n : ℕ) :
        p (z + n • Pi.single i (1 : ℤ)) t = w i (t i) (z i + n) * y := by
      unfold p
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · exact Finset.prod_congr rfl (fun k hk => by
          simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1])
    simp_rw [fac, smul_smul, ← mul_assoc]
    have wz := (hw i (t i)).1 (z i)
    simp only [smul_eq_mul] at wz
    rw [← Finset.sum_smul, ← Finset.sum_mul, ← add_smul, ← add_mul,
      wz, zero_mul, zero_smul]
  have hbox (u : B) : f (fun i => (u i).val) = b u := by
    unfold f
    rw [Finset.sum_eq_single u]
    · simp [p, fun i j => (hw i j).2]
    · intro t _ hne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hne)
      have h0 : p (fun i => (u i).val) t = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(hw i (t i)).2, if_neg hi])
      rw [h0, zero_smul]
    · simp
  exact ⟨f, ⟨hsol,hbox⟩, fun g hg => unique d c hu g f hg.1 hsol
    (fun t => (hg.2 t).trans (hbox t).symm)⟩
end BiBox

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.V1BilateralHeightBox : (∀ (r s : ℕ) (M : Type) [AddCommGroup M],
  let R := AddMonoidAlgebra ℂ (Fin s → ℤ)
  ∀ [Module R M] (d : Fin r → ℕ) (c : Fin r → ℕ → R),
    (∀ i, d i ≠ 0 → IsUnit (c i 0)) →
    let L := Fin r → ℤ
    let B := (i : Fin r) → Fin (d i)
    let e : Fin r → L := fun i : Fin r => Pi.single i (1 : ℤ)
    let sol := fun f : L → M => ∀ (i : Fin r) (z : L),
      f (z + d i • e i) + (∑ j ∈ Finset.range (d i), c i j • f (z + j • e i)) = 0
    ∀ b : B → M, ∃! f : L → M, sol f ∧
      ∀ t : B, f (fun i => ((t i).val : ℤ)) = b t) := by
  classical
  intro r s M _ R _ d c hu L B e sol b
  exact BiBox.box d c hu b
