import Conjectures.TriangleLogSaving.Gl05.Board

open Finset
noncomputable section
namespace PeakGL

def gapSet (v : V) : Finset ℕ :=
  let d := (2*R v).toNat
  let u := (999*R v).toNat
  let z := (896*R v).toNat
  let s := 2*u+d
  {u,u+d,z,z+d,z+2*d,s-z,s-z-d,s-z-2*d}

def emit (v : V) (P : Finset ℕ) := (gapSet v).biUnion fun t => P.image (fun x => x+t)

private lemma offsets (v : V) (hr : 0 < R v) (k : ℕ) :
    k ∈ gapSet v ↔ S v - (k:ℤ) ∈ arms v := by
  simp [gapSet, arms, Fin.exists_fin_succ, D, S]
  omega

theorem alignG {N m : ℕ} {v : V} {U : USet} {t0 : Picks} (h : Ready N m v U t0) :
   let n := spanN v
   let Z := board v U t0
   let P := front n (S v) Z
   let Q := front n (-S v) Z
   let E := emit v P
   (P.image fun x => x+(2*(999*R v).toNat+(2*R v).toNat)) = Q ∧
   E = ((Z ×ˢ arms v).image fun p => face n (p.1+p.2)) := by
  intro n Z P Q E
  have hr := h.ds
  have ample (x : ℤ) (hx : x ∈ Z) : x + S v ≤ (n:ℤ) := by
    have hx' := (h.centers x hx).1.2
    have hh := h.hh.1
    unfold n spanN
    omega
  constructor
  · unfold P Q front
    rw [image_image]
    apply image_congr
    intro x hx
    have hx' := ample x hx
    simp only [Function.comp_apply, face]
    unfold S at hx' ⊢
    omega
  ext y
  constructor
  · intro hy
    obtain ⟨k,hk,hy⟩ := mem_biUnion.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨(x,S v - (k:ℤ)),mem_product.mpr ⟨hx,(offsets v hr k).mp hk⟩,?_⟩
    have hx' := ample x hx
    simp only [face]
    omega
  · intro hy
    obtain ⟨⟨x,d⟩,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hd⟩ := mem_product.mp hp
    have hd' : d ≤ S v := by
      simp [arms, Fin.exists_fin_succ, D] at hd
      unfold S
      omega
    have hx' := ample x hx
    refine mem_biUnion.mpr ⟨(S v-d).toNat,(offsets v hr _).mpr ?_,
      mem_image.mpr ⟨face n (x+S v),mem_image.mpr ⟨x,hx,rfl⟩,?_⟩⟩
    · rw [show S v - ((S v-d).toNat:ℤ) = d by omega]
      exact hd
    simp only [face]
    omega

end PeakGL
