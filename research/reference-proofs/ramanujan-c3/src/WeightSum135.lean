import NormalMove135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
  (hl : L ≤ neutral B) (hn : NormalIn U L)

theorem rootDot_sum (D : BasedDual G B r) (s : Finset (Weight r)) (x : Weight r) :
    rootDot D (∑ z ∈ s, z) x = ∑ z ∈ s, rootDot D z x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootDot,pairing]
  | @insert y s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,rootDot_add,ih]

include hs hl hn in
theorem reflected_sum_zero (hb : b ∈ rootWeights D) {g : GLPoints m ℂ} (hg : g ∈ L)
    (A : Weight r →+ Weight r) (hi : Function.Involutive A) (ha : A b = -b)
    (he : ∀ t, ∃ t', g * D.target.t t * g⁻¹ = D.target.t t' ∧
      ∀ x, wtEval (A x) t = wtEval x t') : rootDot D (∑ z ∈ s, z) b = 0 := by
  have hm : Set.MapsTo A (rootWeights D) (rootWeights D) :=
    fun x hx => move_normal_weight hi he le_rfl
      ⟨le_rfl,fun y hy a h => (neutral B).mul_mem ((neutral B).mul_mem hy h)
        ((neutral B).inv_mem hy)⟩ (hl hg) x hx
  have hU := hn.1.trans hl
  have hA (x) (hx : x ∈ s) : A x ∈ s :=
    (hs _).mpr (move_normal_weight hi he hU hn hg _ ((hs x).mp hx))
  have h (x) (hx : x ∈ s) : x ∈ rootWeights D := by
    obtain ⟨u,hu⟩ := (hs x).mp hx
    exact ⟨u,root_enlarge hU hu⟩
  have e : (∑ x ∈ s, rootDot D x b) = ∑ x ∈ s, -rootDot D x b := by
    apply Finset.sum_bij (fun x _ => A x) hA (fun _ _ _ _ e => hi.injective e)
      (fun x hx => ⟨A x,hA x hx,hi x⟩)
    intro x hx
    have k := rootDot_invariant hm hi (h x hx) hb
    rw [ha] at k
    simpa [rootDot,pairing] using k.symm
  rw [Finset.sum_neg_distrib] at e
  rw [rootDot_sum]
  omega

#print axioms reflected_sum_zero
