import Mathlib
namespace BiBox
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma step (n : ℕ) (c : ℕ → R) (hu : IsUnit (c 0)) :
    ∃ S : Equiv.Perm (Fin (n+1) → M),
    (∀ x (j : Fin n), S x j.castSucc = x j.succ) ∧
    ∀ x, S x (Fin.last n) = -∑ j : Fin (n+1), c j.val • x j := by
  let T (x : Fin (n+1) → M) : Fin (n+1) → M :=
    Fin.snoc (fun j : Fin n => x j.succ) (-∑ j : Fin (n+1), c j.val • x j)
  have low (x) (j : Fin n) : T x j.castSucc = x j.succ := by simp [T]
  have endv (x) : T x (Fin.last n) = -∑ j : Fin (n+1), c j.val • x j := by simp [T]
  obtain ⟨u, eu⟩ := hu
  have inj : Function.Injective T := by
    intro x y h
    have e (j : Fin n) : x j.succ = y j.succ := by rw [← low x j, h, low]
    have a := congrFun h (Fin.last n)
    rw [endv, endv, neg_inj, Fin.sum_univ_succ, Fin.sum_univ_succ] at a
    simp only [e, add_left_inj, Fin.val_zero, ← eu, ← Units.smul_def] at a
    funext j
    refine Fin.cases ?_ e j
    exact (MulAction.injective u) a
  have sur : Function.Surjective T := by
    intro y
    let t := ∑ j : Fin n, c j.succ.val • y j.castSucc
    let x : Fin (n+1) → M := Fin.cons (u⁻¹ • (-y (Fin.last n) - t)) (fun j : Fin n => y j.castSucc)
    refine ⟨x, ?_⟩
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [endv, Fin.sum_univ_succ]
      simp only [x, Fin.cons_succ, Fin.cons_zero, Fin.val_zero, ← eu, ← Units.smul_def,
        smul_inv_smul, t, sub_add_cancel, neg_neg]
    · rw [low]; simp [x]
  exact ⟨Equiv.ofBijective T ⟨inj,sur⟩,low,endv⟩

def good (d : ℕ) (c : ℕ → R) (f : ℤ → M) : Prop :=
  ∀ z : ℤ, f (z + d) + (∑ j ∈ Finset.range d, c j • f (z + j)) = 0

lemma line (d : ℕ) (c : ℕ → R) (hu : d ≠ 0 → IsUnit (c 0)) (b : Fin d → M) :
    ∃! f : ℤ → M, good d c f ∧ ∀ j : Fin d, f j.val = b j := by
  cases d with
  | zero =>
    refine ⟨fun _ => 0, ⟨by simp [good], fun j => Fin.elim0 j⟩, ?_⟩
    intro g hg
    funext z
    simpa using hg.1 z
  | succ n =>
    obtain ⟨S,lo,hi⟩ := step (M := M) n c (hu (by simp))
    let w (z : ℤ) := (S ^ z) b
    have ws (z : ℤ) : w (z+1) = S (w z) := by
      unfold w
      rw [add_comm z 1, zpow_add, zpow_one]
      rfl
    let f (z : ℤ) := w z 0
    have fv (z : ℤ) (j : Fin (n+1)) : f (z + j.val) = w z j := by
      induction j using Fin.induction generalizing z with
      | zero => simp [f]
      | succ j ih =>
        rw [show z + (j.succ.val : ℤ) = (z+1) + j.castSucc.val by simp; omega,
          ih, ws, lo]
    refine ⟨f, ⟨?_, fun j => by simpa [w] using fv 0 j⟩, ?_⟩
    · intro z
      rw [← Fin.sum_univ_eq_sum_range (fun j => c j • f (z + j))]
      simp_rw [fv]
      rw [show z + ((n+1 : ℕ) : ℤ) = (z+1) + (Fin.last n).val by simp; omega,
        fv, ws, hi, neg_add_cancel]
    · rintro g ⟨hg,hb⟩
      let v (z : ℤ) (j : Fin (n+1)) := g (z + j.val)
      have vs (z : ℤ) : v (z+1) = S (v z) := by
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [hi]
          have h := hg z
          rw [← Fin.sum_univ_eq_sum_range (fun j => c j • g (z + j))] at h
          unfold v
          rw [show z + 1 + (Fin.last n).val = z + ((n+1 : ℕ) : ℤ) by simp; omega]
          exact eq_neg_of_add_eq_zero_left h
        · rw [lo]
          unfold v
          congr 1
          simp; omega
      have e (z : ℤ) : v z = w z := by
        induction z using Int.induction_on with
        | zero => funext j; simpa [v, w] using hb j
        | succ z ih => rw [vs, ws, ih]
        | pred z ih => apply S.injective; rw [← vs, ← ws, sub_add_cancel, ih]
      funext z
      simpa [v, f] using congrFun (e z) 0
end BiBox
