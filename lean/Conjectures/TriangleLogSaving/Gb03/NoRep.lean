import Conjectures.TriangleLogSaving.Gb03.Contacts

-- The integer image identification follows our GR05 NoRep.
namespace TideB
open Finset
open scoped Classical

private theorem narrow (P C : Finset ℤ) (f g : ℤ → ℝ) (s : ℤ)
    (hg : ∃ z, g z ≠ 0)
    (hw : ∀ z, g z ≠ 0 → ∃ p ∈ P, ∃ q ∈ P, p+s < z ∧ z < q+s)
    (hr : ∀ z, g z = ∑ j ∈ C, f j * (if z-j ∈ P then 1 else 0)) : False := by
  obtain ⟨z,hz⟩ := hg
  obtain ⟨p,hp,_⟩ := hw z hz
  have hP : P.Nonempty := ⟨p,hp⟩
  let F := C.filter fun j => f j ≠ 0
  have hF : F.Nonempty := by
    by_contra he
    apply hz
    rw [hr]
    apply sum_eq_zero
    intro j hj
    have hj0 : f j = 0 := by
      by_contra hj'
      exact he ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩
    rw [hj0,zero_mul]
  have edge (a b : ℤ) (ha : a ∈ F) (hb : b ∈ P)
      (hu : ∀ j ∈ F, a+b-j ∈ P → j=a) : g (a+b) ≠ 0 := by
    obtain ⟨hc,hf⟩ := mem_filter.mp ha
    rw [hr,sum_eq_single_of_mem a hc]
    · simpa [hb] using hf
    intro j hj hne
    by_cases hj' : f j = 0
    · rw [hj',zero_mul]
    have hn : a+b-j ∉ P := fun h => hne (hu j (mem_filter.mpr ⟨hj,hj'⟩) h)
    simp [hn]
  have hmin := edge _ _ (F.min'_mem hF) (P.min'_mem hP) (by
    intro j hj hj'
    have := F.min'_le j hj
    have := P.min'_le _ hj'
    omega)
  have hmax := edge _ _ (F.max'_mem hF) (P.max'_mem hP) (by
    intro j hj hj'
    have := F.le_max' j hj
    have := P.le_max' _ hj'
    omega)
  obtain ⟨l,hl,_,_,hl',_⟩ := hw _ hmin
  obtain ⟨_,_,u,hu,_,hu'⟩ := hw _ hmax
  have := P.min'_le l hl
  have := P.le_max' u hu
  have := F.min'_le _ (F.max'_mem hF)
  omega

private lemma markNear {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t)
    {Z : Finset ℤ} {y : ℤ} (i : Fin 3) (hm : mark Z v (up i) y ≠ 0) :
    ∃ x ∈ Z, x-B v < y ∧ y < x+B v := by
  have hd : -B v < D v (up i) ∧ D v (up i) < B v := by
    have := h.ds
    fin_cases i <;> norm_num [up,D,B,Fin.castLE] <;> omega
  have hb : 0 < B v := by unfold B; have := h.ds; omega
  by_cases h0 : y ∈ Z
  · exact ⟨y,h0,by omega,by omega⟩
  by_cases h1 : y-D v (up i) ∈ Z
  · exact ⟨_,h1,by omega,by omega⟩
  by_cases h2 : y+D v (up i) ∈ Z
  · exact ⟨_,h2,by omega,by omega⟩
  simp [mark,col,h0,h1,h2] at hm

theorem noRep {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t) {E : Finset ℕ}
   (hz : ∀ x ∈ wide v (board v U t), 1 ≤ x - S v ∧ x + S v < spanN v)
   (W : Finset ℕ) (hn : W.Nonempty) (he : W ⊆ E)
   (i : Fin 3) (hw : ∀ x ∈ E, (if x ∈ W then (1:ℝ) else 0) =
     panel (spanN v) v (board v U t) (up i) x) :
let P := front (spanN v) (S v) (wide v (board v U t))
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
¬ ∃ C v, rep (one W) C v := by
  intro P one cv ind Pz Ez ext rep
  rintro ⟨C,f,hf⟩
  have eE : Ez = E.image (fun x : ℕ => (x:ℤ)) := by
    ext x
    simp [Ez,Finset.bind_def]
  have eP : Pz = P.image (fun x : ℕ => (x:ℤ)) := by
    ext x
    simp [Pz,Finset.bind_def]
  refine narrow Pz C f (ext (one W)) (S v) ?_ ?_ hf
  · obtain ⟨x,hx⟩ := hn
    have hxe : (x:ℤ) ∈ Ez := eE.symm ▸ mem_image_of_mem _ (he hx)
    exact ⟨x,by simp [ext,one,hxe,hx]⟩
  intro z hz'
  have hze : z ∈ Ez := by
    by_contra he'
    simp [ext,he'] at hz'
  rw [eE] at hze
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hze
  have hx' : mark (board v U t) v (up i) ((spanN v:ℤ)-x) ≠ 0 := by
    change panel _ _ _ _ _ ≠ 0
    rw [← hw x hx]
    simpa [ext,one,eE,hx] using hz'
  obtain ⟨a,ha,hl,hr⟩ := markNear h i hx'
  have point (b : ℤ) (hb : b ∈ wings v) :
      (spanN v:ℤ)-(a+b+S v) ∈ Pz := by
    have hab : a+b ∈ wide v (board v U t) := mem_biUnion.mpr
      ⟨a,ha,mem_image_of_mem _ hb⟩
    have ht : face (spanN v) (a+b+S v) ∈ P := mem_image_of_mem _ hab
    rw [eP]
    exact mem_image.mpr ⟨_,ht,Int.toNat_of_nonneg (sub_nonneg.mpr (hz _ hab).2.le)⟩
  exact ⟨_,point (B v) (by simp [wings]),_,point (-B v) (by simp [wings]),by omega,by omega⟩

end TideB
