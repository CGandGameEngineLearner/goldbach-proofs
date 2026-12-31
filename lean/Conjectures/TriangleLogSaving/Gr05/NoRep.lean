import Conjectures.TriangleLogSaving.Gr05.Stage

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

private theorem noRepShifts {n : ℕ} {T P Q : Finset ℕ} {U V : ℤ}
    (hp : Print n T P Q U V) (htn : ∀ z ∈ T, z ≤ n)
    (x : ℕ) (hx : x ∈ back n T) :
    (x:ℤ)-U ∈ P.image (fun y : ℕ => (y:ℤ)) ∧ (x:ℤ)-V ∈ P.image (fun y : ℕ => (y:ℤ)) := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  rw [Nat.cast_sub (htn z hz)]
  have h (w : ℤ) (hw : w = (n:ℤ)-z-U ∨ w = (n:ℤ)-z-V) :
      w ∈ P.image (fun y : ℕ => (y:ℤ)) := by
    by_contra hnot
    let f := fun y : ℤ => if y = w then (1:ℝ) else 0
    have hf (y : ℤ) : 0 ≤ f y := by unfold f; split <;> norm_num
    have hzero : (∑ p ∈ P, f p) = 0 :=
      sum_eq_zero fun p h => ite_eq_right (fun (he : (p:ℤ) = w) => hnot (mem_image.mpr ⟨p,h,he⟩))
    rw [hp.p f] at hzero
    have hpos : 0 < f ((n:ℤ)-z-U) + f ((n:ℤ)-z-V) := by
      rcases hw with rfl | rfl
      · exact add_pos_of_pos_of_nonneg (by simp [f]) (hf _)
      · exact add_pos_of_nonneg_of_pos (hf _) (by simp [f])
    exact (sum_pos' (fun t (_ : t ∈ T) => add_nonneg (hf ((n:ℤ)-t-U))
      (hf ((n:ℤ)-t-V))) ⟨z,hz,hpos⟩).ne hzero.symm
  exact ⟨h _ (.inl rfl),h _ (.inr rfl)⟩

theorem noRep {n : ℕ} {T P Q E : Finset ℕ} {U V : ℤ} (hp : Print n T P Q U V)
    (ht : T.Nonempty) (htn : ∀ z ∈ T, z ≤ n) (he : back n T ⊆ E) :
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
¬ ∃ C f, rep (marker (back n T)) C f := by
  intro cv ind Pz Ez ext rep
  rintro ⟨C,f,hr⟩
  have castImg (S : Finset ℕ) : S.image (fun x => (x:ℤ)) = S.image (fun x : ℕ => (x:ℤ)) := by
    ext y
    simp [Finset.bind_def]
  have hPz : Pz = P.image (fun x : ℕ => (x:ℤ)) := castImg P
  have hEz : Ez = E.image (fun x : ℕ => (x:ℤ)) := castImg E
  obtain ⟨z,hz⟩ := ht
  have hw : n-z ∈ back n T := mem_image_of_mem _ hz
  have hP : Pz.Nonempty := by rw [hPz]; exact ⟨_,(noRepShifts hp htn _ hw).1⟩
  let F := C.filter (fun j => f j ≠ 0)
  have hF : F.Nonempty := by
    by_contra hn
    have h0 : cv C f (ind Pz) ((n:ℤ)-z) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [show f j = 0 by exact not_ne_iff.mp fun h => hn ⟨j,mem_filter.mpr ⟨hj,h⟩⟩,zero_mul]
    have h1 := (hr ((n:ℤ)-z)).trans h0
    have hmem : ((n-z:ℕ):ℤ) ∈ Ez := by rw [hEz]; exact mem_image_of_mem _ (he hw)
    rw [← Nat.cast_sub (htn z hz)] at h1
    simp [ext,hmem,marker,hw] at h1
  have endpoint (j p : ℤ) (hj : j ∈ F) (hp' : p ∈ Pz)
      (hu : ∀ i ∈ F, j+p-i ∈ Pz → i = j) :
      j+p-U ∈ Pz ∧ j+p-V ∈ Pz := by
    have hcv : cv C f (ind Pz) (j+p) = f j := by
      unfold cv
      rw [sum_eq_single_of_mem j (mem_filter.mp hj).1]
      · simp [ind,hp']
      · intro i hi hne
        by_cases h : f i = 0
        · rw [h,zero_mul]
        have hn : j+p-i ∉ Pz := fun h' => hne (hu i (mem_filter.mpr ⟨hi,h⟩) h')
        simp [ind,hn]
    have hne : ext (marker (back n T)) (j+p) ≠ 0 := by
      rw [hr (j+p), hcv]
      exact (mem_filter.mp hj).2
    have hm : j+p ∈ Ez := by
      by_contra h
      exact hne (ite_eq_right h)
    rw [hEz] at hm
    obtain ⟨x,hx,hxe⟩ := mem_image.mp hm
    have hxb : x ∈ back n T := by
      by_contra h
      rw [← hxe] at hne
      simp [ext,marker,h] at hne
    rw [← hxe,hPz]
    exact noRepShifts hp htn _ hxb
  have hmin := endpoint _ _ (min'_mem F hF) (min'_mem Pz hP) (by
    intro i hi hpi
    have := min'_le F i hi
    have := min'_le Pz _ hpi
    omega)
  have hmax := endpoint _ _ (max'_mem F hF) (max'_mem Pz hP) (by
    intro i hi hpi
    have := le_max' F i hi
    have := le_max' Pz _ hpi
    omega)
  apply hp.ne
  have := min'_le Pz _ hmin.1
  have := min'_le Pz _ hmin.2
  have := le_max' Pz _ hmax.1
  have := le_max' Pz _ hmax.2
  have := min'_le F _ (max'_mem F hF)
  omega

end Crown
