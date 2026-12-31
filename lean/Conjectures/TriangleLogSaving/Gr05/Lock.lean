import Conjectures.TriangleLogSaving.Gr05.Lag

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem lockSym (S : Finset ℤ) :
    sym S (fun x => if x ∈ S then 1 else 0) := by
  have e (x : ℤ) : (if x ∈ S then (1:ℝ) else 0) =
      ∑ y ∈ S, if x = y then (1:ℝ) else 0 := by simp
  intro d
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  exact if_congr (by omega) rfl rfl

private theorem lockImage (T : Finset ℕ) :
    minusT T = T.image (fun a : ℕ => -(a:ℤ)) := by
  ext z
  simp [minusT, Finset.bind_def, Finset.pure_def, eq_comm]

private theorem lockReach {n : ℕ} {T : Finset ℕ} (ht : ∀ z ∈ T, z ≤ n) (x : ℤ) :
    x ∈ reach n (back n T) ↔ x ∈ minusT T := by
  rw [lockImage, mem_image]
  constructor
  · rintro ⟨e,he,hex⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact ⟨z,hz,by have := ht z hz; omega⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨n-z,mem_image_of_mem _ hz, by have := ht z hz; omega⟩

theorem lock {n : ℕ} {C P Q E : Finset ℕ} {U V : ℤ} {a p : ℕ} {r : ZMod p}
    (hp : Print n (insert a C) P Q U V) (he : E ⊆ Icc 1 n) (hP : P ⊆ Icc 1 n)
    (hQ : Q ⊆ Icc 1 n) (h : 1 ≤ n) (ep : Disjoint E P) (eq : Disjoint E Q)
    (hs : back n (insert a C) ⊆ E) (ht : ∀ z ∈ insert a C, z ≤ n)
    (hc : Corona (minusT C) (-(a:ℤ)) (reach n E) p r) :
    (∀ d ∈ Icc 1 n, ∑ x ∈ back n (insert a C), lag P Q d x = 0) ∧
    ∀ w : ℕ → ℝ, ((∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ Icc 1 n, ∑ x ∈ E, lag P Q d x * w x = 0)) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ x ∈ E, w x = t * marker (back n (insert a C)) x := by
  constructor
  · have es : extend n (back n (insert a C)) (fun _ => 1) =
        fun x => if x ∈ minusT (insert a C) then 1 else 0 := by
      funext x
      simp only [extend, lockReach ht]
    have v := (valid hp (hs.trans he) hP hQ h (ep.mono_left hs) (eq.mono_left hs)
      (fun _ => 1)).mpr (es.symm ▸ lockSym (minusT (insert a C)))
    simpa only [mul_one] using v
  rintro w ⟨hw,hw'⟩
  have ei : minusT (insert a C) = insert (-(a:ℤ)) (minusT C) := by
    rw [lockImage, lockImage, image_insert]
  have v := (valid hp he hP hQ h ep eq w).mp hw'
  rw [ei] at v
  have bd (x : ℤ) : 0 ≤ extend n E w x ∧ extend n E w x ≤ 1 := by
    unfold extend
    split
    · rename_i hx
      obtain ⟨z,hz,e⟩ := hx
      rw [← e, Int.toNat_natCast]
      exact hw z hz
    · simp
  have ss (x : ℤ) : extend n E w x ≠ 0 → x ∈ reach n E := by
    intro hh
    by_contra hn
    exact hh (ite_eq_right hn)
  have sol := solve hc (extend n E w) (fun x => (bd x).1) ss v
  refine ⟨_,(bd (-(a:ℤ))).1,(bd _).2,?_⟩
  intro x hx
  have hx' : (x:ℤ)-n ∈ reach n E := ⟨x,hx,by omega⟩
  have ex : extend n E w ((x:ℤ)-n) = w x := by simp [extend,hx']
  have mem : (x:ℤ)-n ∈ insert (-(a:ℤ)) (minusT C) ↔ x ∈ back n (insert a C) := by
    rw [← ei, ← lockReach ht]
    constructor
    · rintro ⟨z,hz,hz'⟩
      rwa [show x = z by omega]
    · exact fun hx => ⟨x,hx,by omega⟩
  rw [← ex, sol, marker, if_congr mem rfl rfl]
  split <;> simp

end Crown
