import SlotRegular
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


theorem regular_outer_eq (hc : ZClosed (neutral B)) {n : ℕ} (s : Fin n) (a : B.G) :
    (fun x : Fin n → B.G => if B.proj (x s) = B.proj a then (1 : ℂ) else 0) ∈
      regularTuples B.G n := by
  let t := fun (x : Fin n → B.G) (j : Fin n) => a⁻¹*x j
  have ha : RegularSlot (fun _ : Fin n → B.G => a) :=
    ⟨fun l => (regularTuples B.G n).algebraMap_mem (l a.val.val),
     fun l => (regularTuples B.G n).algebraMap_mem (l (a.val⁻¹).val)⟩
  have ht (j) : RegularSlot (fun x => t x j) := ha.inv.mul (RegularSlot.coord j)
  obtain ⟨p,hp⟩ := regular_neutral B hc s
  have he := regular_substitute ht p
  rw [hp] at he
  simp only [Function.comp_def,t,map_mul,map_inv,inv_mul_eq_one] at he
  simpa only [eq_comm] using he

theorem regular_outer_fun (hc : ZClosed (neutral B)) {n : ℕ} (s : Fin n) (f : B.Delta → ℂ) :
    (fun x : Fin n → B.G => f (B.proj (x s))) ∈ regularTuples B.G n := by
  let := Fintype.ofFinite B.proj.range
  choose a ha using fun d : B.proj.range => d.property
  let p := fun d : B.proj.range => fun x : Fin n → B.G =>
    if B.proj (x s) = B.proj (a d) then (1 : ℂ) else 0
  have e : (fun x : Fin n → B.G => f (B.proj (x s))) = ∑ d, f d.val • p d := by
    funext x
    let y : B.proj.range := ⟨_,x s,rfl⟩
    rw [Finset.sum_apply,Finset.sum_eq_single y]
    · simp [p,ha,y]
    · intro d _ hd
      have h : B.proj (x s) ≠ d.val := fun e => hd (Subtype.ext e.symm)
      simp [p,ha,h]
    · simp
  rw [e]
  exact (regularTuples B.G n).sum_mem fun d _ =>
    (regularTuples B.G n).toSubmodule.smul_mem _ (regular_outer_eq B hc s (a d))
