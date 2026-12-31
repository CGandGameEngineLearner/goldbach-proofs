import Conjectures.TriangleLogSaving.Gr05.Stage

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem lagExt (n : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) (y : ℤ) :
    extend n E w (y-n) = ∑ x ∈ E, if (x:ℤ) = y then w x else 0 := by
  unfold extend
  split
  · rename_i hy
    obtain ⟨x,hx,he⟩ := hy
    have e : y = (x:ℤ) := by omega
    subst y
    rw [sum_eq_single_of_mem x hx]
    · simp
    · intro z _ h
      exact ite_eq_right (by exact_mod_cast h)
  · rename_i hy
    symm
    apply sum_eq_zero
    intro x hx
    exact ite_eq_right (fun he => hy ⟨x,hx,by omega⟩)

private theorem lagSide (n : ℕ) (S E : Finset ℕ) (w : ℕ → ℝ) (d : ℤ)
    (hs : Disjoint E S) :
    (∑ x ∈ E, ((S.filter fun p => Nat.dist p x = d.natAbs).card:ℝ) * w x) =
    ∑ p ∈ S, (extend n E w (p+d-n) + extend n E w (p-d-n)) := by
  simp_rw [lagExt, ← sum_add_distrib]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun x hx => ?_
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hne : x ≠ p := fun h => disjoint_left.mp hs hx (h.symm ▸ hp)
  unfold Nat.dist
  split_ifs <;> first | omega | simp

private theorem lagTail (f : ℤ → ℝ) (p : ℤ) (hp : p ≠ 0)
    (hf : ∀ x, f (x+p) = f x) (hz : ∀ᶠ x : ℤ in atTop, f x = 0) :
    ∀ x, f x = 0 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp hz
  have hh (x : ℤ) : f (x+|p|) = f x := by
    rcases le_total 0 p with h|h
    · rw [abs_of_nonneg h, hf]
    · rw [abs_of_nonpos h]
      simpa using (hf (x + -p)).symm
  intro x
  have e (k : ℕ) : f (x + k*|p|) = f x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hh, ih]
  rw [← e (B-x).toNat]
  apply hB
  have a : 1 ≤ |p| := by have := abs_pos.mpr hp; omega
  nlinarith [show B-x ≤ ((B-x).toNat:ℤ) by omega]

private theorem lagCancel (g : ℤ → ℝ) (U V : ℤ) (hn : U ≠ V) (hs : U+V ≠ 0)
    (hz : ∀ᶠ x : ℤ in atTop, g x = 0)
    (he : ∀ d, g (d-U) + g (d-V) = g (d+U) + g (d+V)) :
    ∀ d, g d = 0 := by
  have h := lagTail (fun d => g (d-U) + g (d-V)) (U+V) hs (by
    intro x
    rw [show x+(U+V)-U = x+V by omega, show x+(U+V)-V = x+U by omega, add_comm, he]) (by
    obtain ⟨B,hB⟩ := eventually_atTop.mp hz
    filter_upwards [eventually_ge_atTop (B + max U V)] with x hx
    rw [hB _ (by omega), hB _ (by omega), add_zero])
  have a (x : ℤ) : g (x+(U-V)) = -g x := by
    have h' := h (x+U)
    rw [add_sub_cancel_right, add_sub_assoc] at h'
    linarith
  refine lagTail g ((U-V)+(U-V)) (by omega) ?_ hz
  intro x
  rw [← add_assoc, a, a, neg_neg]

private def lagF (T : Finset ℕ) (v : ℤ → ℝ) (d : ℤ) :=
  ∑ z ∈ T, v (-(z:ℤ)+d)

private theorem lagFormula {n : ℕ} {T P Q E : Finset ℕ} {U V : ℤ}
    (hp : Print n T P Q U V) (ep : Disjoint E P) (eq : Disjoint E Q)
    (w : ℕ → ℝ) (d : ℤ) :
    let F := lagF T (extend n E w)
    let g := fun x => F x - F (-x)
    ∑ x ∈ E, lag P Q d.natAbs x * w x =
      (g (d-U) + g (d-V)) - (g (d+U) + g (d+V)) := by
  intro F g
  simp only [lag, sub_mul, sum_sub_distrib]
  rw [lagSide n P E w d ep, lagSide n Q E w d eq]
  let f := fun p : ℤ => extend n E w (p+d-n) + extend n E w (p-d-n)
  rw [hp.p f, hp.q f]
  simp only [g,F,lagF,f,sum_add_distrib]
  simp_rw [show ∀ z s : ℤ, (n:ℤ)-z-s+d-n = -z+(d-s) by intros; omega,
    show ∀ z s : ℤ, (n:ℤ)-z-s-d-n = -z+ -(d+s) by intros; omega,
    show ∀ z s : ℤ, (n:ℤ)-z+s+d-n = -z+(d+s) by intros; omega,
    show ∀ z s : ℤ, (n:ℤ)-z+s-d-n = -z+ -(d-s) by intros; omega]
  ring

theorem valid {n : ℕ} {T P Q E : Finset ℕ} {U V : ℤ} (hp : Print n T P Q U V) (he : E ⊆ Icc 1 n) (hP : P ⊆ Icc 1 n) (hQ : Q ⊆ Icc 1 n) (h : 1 ≤ n) (ep : Disjoint E P) (eq : Disjoint E Q) (w : ℕ → ℝ) :
   (∀ d ∈ Icc 1 n, ∑ x ∈ E, lag P Q d x * w x = 0) ↔ sym (minusT T) (extend n E w) := by
  let F := lagF T (extend n E w)
  let g := fun x => F x - F (-x)
  have ht : sym (minusT T) (extend n E w) ↔ ∀ d, g d = 0 := by
    have hi : Set.InjOn (fun z : ℕ => -(z:ℤ)) ↑T := by
      intro x _ y _ heq
      simpa using heq
    unfold sym
    apply forall_congr'
    intro d
    have im : minusT T = T.image (fun a : ℕ => -(a:ℤ)) := by
      ext z
      simp [minusT, Finset.bind_def, Finset.pure_def, eq_comm]
    rw [im]
    rw [sum_image hi, sum_image hi]
    simp only [g,F,lagF,sub_eq_zero]
    simp only [sub_eq_add_neg]
  rw [ht]
  constructor
  · intro hs
    refine lagCancel g U V hp.ne hp.shift ?_ ?_
    · filter_upwards [eventually_ge_atTop (((T.sup id:ℕ):ℤ)+n+n)] with x hx
      have e (z : ℕ) (hz : z ∈ T) : (z:ℤ) ≤ ((T.sup id:ℕ):ℤ) := by
        exact_mod_cast (show z ≤ T.sup id from le_sup (f:=id) hz)
      have hv (y : ℤ) (hy : y > 0 ∨ y < -(n:ℤ)) : extend n E w y = 0 := by
        apply ite_eq_right
        rintro ⟨z,hz,hz'⟩
        have := mem_Icc.mp (he hz)
        omega
      have hn : (1:ℤ) ≤ n := by exact_mod_cast h
      unfold g F lagF
      rw [sum_eq_zero (fun z hz => hv _ (by have := e z hz; omega)),
          sum_eq_zero (fun z hz => hv _ (by have := e z hz; omega)), sub_zero]
    · intro d
      apply sub_eq_zero.mp
      rw [← lagFormula hp ep eq w d]
      by_cases hin : d.natAbs ∈ Icc 1 n
      · exact hs _ hin
      apply sum_eq_zero
      intro x hx
      have hx' := mem_Icc.mp (he hx)
      have empty (S : Finset ℕ) (hS : S ⊆ Icc 1 n) (hD : Disjoint E S) :
          (S.filter fun p => Nat.dist p x = d.natAbs) = ∅ := by
        rw [filter_eq_empty_iff]
        intro p hp'
        have hn : p ≠ x := fun heq => disjoint_left.mp hD hx (heq ▸ hp')
        have := mem_Icc.mp (hS hp')
        rw [mem_Icc] at hin
        unfold Nat.dist
        omega
      simp [lag, empty P hP ep, empty Q hQ eq]
  · intro hs d _
    have hd := lagFormula hp ep eq w d
    rw [Int.natAbs_natCast] at hd
    change _ = (g _ + g _) - (g _ + g _) at hd
    simpa only [hs, add_zero, sub_zero] using hd

end Crown
