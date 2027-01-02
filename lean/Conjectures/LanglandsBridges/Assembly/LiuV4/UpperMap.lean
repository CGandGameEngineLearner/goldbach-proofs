import Conjectures.LanglandsBridges.Assembly.LiuV4.RadicalPoly
namespace LiuGlobalTransfer.Extension
open ICv RadA
set_option maxHeartbeats 5000000
variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field E]
  {A : Subgroup (G I E)} {D : Subgroup (G J E)}
def Matches (t : A ≃* D) (w : I → ℤ) (v : J → ℤ) :=
    ∀ s : Eˣ, ∃ a : A, a.val = diag w s ∧ (t a).val = diag v s

theorem Matches.symm {t : A ≃* D} {w : I → ℤ} {v : J → ℤ}
    (h : Matches t w v) : Matches t.symm v w := by
  intro s
  obtain ⟨a,ha,he⟩ := h s
  exact ⟨t a,he,by rw [t.symm_apply_apply,ha]⟩

def upperAt (w b : I → ℤ) (s : Eˣ) (x : G I E) :=
  ∀ i j, w i ≤ w j → x.val i j = if i=j then (s.val ^ b i) else 0

theorem rad_iff (w : I → ℤ) (x : G I E) :
    depth w 1 x ↔ ∀ i j, w i ≤ w j → x.val i j = (1 : TMA.M I E) i j := by
  simp only [depth,up,dif,Matrix.sub_apply,sub_eq_zero,Nat.cast_one,show ∀ a b : ℤ, a - b < 1 ↔ a ≤ b by intros;omega]

theorem upper_iff (w b : I → ℤ) (s : Eˣ) (x : G I E) :
    upperAt w b s x ↔ depth w 1 (x * (diag b s)⁻¹) := by
  rw [rad_iff]
  unfold upperAt
  refine forall_congr' fun i => forall_congr' fun j => imp_congr Iff.rfl ?_
  change _ ↔ (x.val * Matrix.diagonal (fun k => (s ^ b k).inv)) i j = _
  rw [Matrix.mul_diagonal,Matrix.one_apply]
  have h (l : I) : s.val ^ b l = (s ^ b l).val := by simp
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,h]
    exact ⟨fun hz => by rw [hz,Units.val_inv], fun hz => by
      rw [← mul_one (x.val i i), ← (s^b i).inv_val, ← mul_assoc,hz,one_mul]⟩
  · rw [ite_eq_right he,ite_eq_right he,mul_eq_zero]
    exact (or_iff_left ((s ^ b j)⁻¹).ne_zero).symm

theorem depthEquiv [Infinite E] (w : I → ℤ) (v : J → ℤ) (t : A ≃* D)
    (f : Pol I J) (r : Pol J I)
    (hf : ∀ x, coord (t x).val = applyP f x.val)
    (hr : ∀ y, coord (t.symm y).val = applyP r y.val)
    (ht : Matches t w v) (x : A) : depth w 1 x.val ↔ depth v 1 (t x).val := by
  refine ⟨depthMap w v t f hf ht x, fun h => ?_⟩
  simpa only [t.symm_apply_apply] using depthMap v w t.symm r hr ht.symm (t x) h

theorem upperEquiv [Infinite E] (w b : I → ℤ) (v c : J → ℤ) (t : A ≃* D)
    (f : Pol I J) (r : Pol J I)
    (hf : ∀ x, coord (t x).val = applyP f x.val)
    (hr : ∀ y, coord (t.symm y).val = applyP r y.val)
    (ht : Matches t w v) (hb : Matches t b c) (s : Eˣ) (x : A) :
    upperAt w b s x.val ↔ upperAt v c s (t x).val := by
  obtain ⟨a,ha,he⟩ := hb s
  rw [upper_iff,upper_iff,←ha,←he]
  have eq := depthEquiv w v t f r hf hr ht (x*a⁻¹)
  rw [map_mul,map_inv] at eq
  exact eq
#print axioms upperEquiv
end LiuGlobalTransfer.Extension
