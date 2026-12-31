import Conjectures.TriangleLogSaving.Gc06.RealTable
import Conjectures.TriangleLogSaving.Gc06.Divide

open Finset
open scoped Classical
noncomputable section
namespace TileC

private theorem transferRep {k N m : ℕ} {v : V k} (h : Ready N m v)
    (i : Fin 3) (W : Finset ℕ) (ht : tableSum v i.castSucc W) :
    ∃ (C : Finset ℤ) (a : ℤ → ℝ), ∀ f : ℤ → ℝ,
      (∑ x ∈ W, f (x:ℤ)) = ∑ j ∈ C, a j * ∑ x ∈ v.P, f ((x:ℤ)+j) := by
  obtain ⟨D,b,hb⟩ := divide v.s h.hs (basisOK h.hs) i.castSucc
  have hi : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
  have bd (d) (hd : d ∈ shape k 3) (j) : |d j| ≤ 16 := by
    obtain ⟨ε,_,rfl⟩ := mem_image.mp hd
    unfold digit
    split_ifs <;> norm_num
  have inj : Set.InjOn (enc v.s) (shape k 3) :=
    fun d hd e he => coords h.hs (bd d hd) (bd e he)
  refine ⟨D.image (· + v.S),fun j => b (j-v.S),fun f => ?_⟩
  let F (u : ℤ) := (∑ y ∈ v.L, f ((v.n:ℤ)-y+u)) - ∑ y ∈ v.R, f ((v.n:ℤ)-y+u)
  rw [ht f, sum_image (show Set.InjOn (· + v.S) D from fun _ _ _ _ e => add_right_cancel e)]
  simp only [tilt,ite_eq_right hi,sub_zero,add_sub_cancel_right]
  refine (imageShape h.hs i F).trans ((hb F).trans ?_)
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  apply congrArg (b j * ·)
  rw [seed,sum_image inj]
  refine Eq.trans ?_ ((realTable h).1 (fun x => f (x+(j+v.S)))).symm
  refine sum_congr rfl fun d _ => ?_
  simp only [F,show tilt v.S 3 = v.S from rfl]
  congr 1 <;> refine sum_congr rfl fun y _ => ?_ <;> congr 1 <;> omega

private theorem atomSum (T : Finset ℕ) (z : ℤ) :
    (∑ x ∈ T, if (x:ℤ) = z then (1:ℝ) else 0) =
      if z ∈ T.image (fun x => (x:ℤ)) then 1 else 0 := by
  have e : T.image (fun x => (x:ℤ)) = T.image (fun x : ℕ => (x:ℤ)) := by
    ext y
    simp [Finset.bind_def]
  rw [e, ← sum_image (show Set.InjOn (fun x : ℕ => (x:ℤ)) T from
    fun _ _ _ _ h => Int.ofNat_injective h) (f := fun x => if x = z then (1:ℝ) else 0)]
  simp

theorem represent {k N m : ℕ} {v : V k} (h : Ready N m v) :
let P := v.P
let E := v.E
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
∀ (i : Fin 3) (W : Finset ℕ), W ⊆ v.E → tableSum v i.castSucc W → ∃ C a, rep (one W) C a := by
  intro P E one cv ind Pz Ez ext rep i W hW ht
  obtain ⟨C,a,ha⟩ := transferRep h i W ht
  refine ⟨C,a,fun z => ?_⟩
  refine Eq.trans ?_ ((ha (fun x => if x = z then 1 else 0)).trans ?_)
  · rw [atomSum]
    simp only [ext,Ez,E,one]
    by_cases hz : z ∈ v.E.image (fun x => (x:ℤ))
    · obtain ⟨x,hx,rfl⟩ : ∃ x ∈ v.E, (x:ℤ) = z := by
        simpa [Finset.bind_def] using hz
      simp [Finset.bind_def,hx]
    · rw [ite_eq_right hz]
      symm
      apply ite_eq_right
      simp [Finset.bind_def] at hz ⊢
      exact fun x hx => hz x (hW hx)
  · refine sum_congr rfl fun j _ => ?_
    refine congrArg (a j * ·) (Eq.trans ?_ (atomSum v.P (z-j)))
    exact sum_congr rfl fun x _ => by simp only [eq_sub_iff_add_eq]

end TileC
