import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Reg
import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.CommBase

namespace BR
variable {m : ℕ} {R : Type} [CommRing R]

theorem addSq (u : M m R) (hu : u*u = 0) (s t : R) :
    (1 + s • u) * (1 + t • u) = 1 + (s+t) • u := by
  simp only [mul_add,add_mul,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul,hu,smul_zero,add_smul]
  abel

def groupX (u : M m R) (hu : u*u = 0) (s : R) : G m R :=
  ⟨1+s • u,1+(-s) • u,by rw [addSq u hu]; simp,by rw [addSq u hu]; simp⟩

theorem invEq {u : M m R} {x : G m R} {s : R} (h : x.val = 1 + s • u) (hu : u*u = 0) :
    (x⁻¹).val = 1 + (-s) • u := by
  rw [show x = groupX u hu s from Units.ext h]
  rfl

theorem genInv {S : Masks m} {x : G m R} (h : gen S x) : gen S x⁻¹ := by
  obtain ⟨i,j,s,hij,h⟩ := h
  refine ⟨i,j,-s,hij,?_⟩
  rcases h with h|⟨h,p⟩|⟨h,p⟩
  · exact .inl (invEq h (Asq i j hij))
  · exact .inr (.inl ⟨h,invEq p (Psq _ _)⟩)
  · exact .inr (.inr ⟨h,invEq p (Nsq _ _)⟩)

theorem genInd {S : Masks m} (Q : G m R → Prop) (hg : ∀ x, gen S x → Q x)
    (hone : Q 1) (hm : ∀ x y, Q x → Q y → Q (x*y)) {x : G m R} (hx : x ∈ H S) : Q x := by
  suffices Q x ∧ Q x⁻¹ from this.1
  unfold H at hx
  induction hx using Subgroup.closure_induction with
  | mem g h => exact ⟨hg g h,hg _ (genInv h)⟩
  | one => exact ⟨hone,by simpa⟩
  | mul x y _ _ h k => exact ⟨hm x y h.1 k.1, by rw [mul_inv_rev]; exact hm _ _ k.2 h.2⟩
  | inv x _ h => exact ⟨h.2,by rw [inv_inv];exact h.1⟩

theorem suppGen {S : Masks m} {x : G m R} (h : gen S x) : supp S x := by
  obtain ⟨a,b,t,hab,h⟩ := h
  intro i j e
  rcases h with h|⟨hp,h⟩|⟨hn,h⟩
  · rw [h,add_sub_cancel_left] at e
    cases i <;> cases j <;> simp [A,E,Matrix.single_apply] at e
    · simp only [Reach]; omega
    · simp only [Reach]; omega
  · rw [h,add_sub_cancel_left] at e
    cases i <;> cases j <;> simp [P,E,Matrix.single_apply] at e
    rename_i i j
    by_cases f : a = i ∧ b = j
    · exact ⟨a,b,.inl hp,f.1.ge,f.2.ge⟩
    by_cases g : b = i ∧ a = j
    · exact ⟨b,a,.inr hp,g.1.ge,g.2.ge⟩
    simp [f,g] at e
  · rw [h,add_sub_cancel_left] at e
    cases i <;> cases j <;> simp [N,E,Matrix.single_apply] at e
    rename_i i j
    by_cases f : a = i ∧ b = j
    · exact ⟨a,b,.inl hn,f.1.le,f.2.le⟩
    by_cases g : b = i ∧ a = j
    · exact ⟨b,a,.inr hn,g.1.le,g.2.le⟩
    simp [f,g] at e

theorem support {S : Masks m} (hs : Reg S) {x : G m R} (hx : x ∈ H S) : supp S x :=
  genInd (supp S) (fun _ => suppGen) (by intro i j h; simp at h)
    (fun _ _ => suppMul hs) hx

theorem addH {S : Masks m} (hs : Reg S) : additive R S :=
  fun _ hx _ hy => suppAdd hs (support hs hx) (support hs hy)
end BR