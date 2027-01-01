import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Support

namespace BR
variable {m : ℕ} {R : Type} [CommRing R]

theorem psiA {i j : Fin m} (hij : i.val+1=j.val) (s : R) (x : G m R)
    (hx : x.val = 1+s • A i j) : ψ x = s := by
  unfold ψ
  rw [Finset.sum_eq_single i,Finset.sum_eq_single j]
  · simp [hij,hx,A,E,Matrix.one_apply,show i ≠ j by omega]
  · intro b _ hb
    split
    · omega
    · rfl
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    split
    · simp [hx,A,E,Matrix.one_apply,Matrix.single_apply,ha,ha.symm,show a ≠ b by omega]
    · rfl
  · simp

theorem psiP {i j : Fin m} (s : R) (x : G m R)
    (hx : x.val = 1+s • P i j) : ψ x = 0 := by
  unfold ψ
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  split
  · simp [hx,P,Matrix.one_apply,show a ≠ b by omega]
  · rfl

theorem sepP {B : Masks m} (hb : Reg B) {i j : Fin m} (hij : i < j)
    (he : (i,j) ∉ B.1) (s : R) (x : G m R) (hx : x.val = 1+s • P i j)
    (hx' : x ∈ H B) : s = 0 := by
  by_contra h
  have hs := support hb hx' (Sum.inl i) (Sum.inr j) (by
    rw [hx,add_sub_cancel_left]
    simp [P,E,Matrix.single_apply,hij.ne,hij.ne',h])
  obtain ⟨a,b,hab,ha,hb'⟩ := hs
  exact he (hb.down a b i j hab ha hb' hij)

theorem psiN {i j : Fin m} (s : R) (x : G m R)
    (hx : x.val = 1+s • N i j) : ψ x = 0 := by
  unfold ψ
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  split
  · simp [hx,N,Matrix.one_apply,show a ≠ b by omega]
  · rfl

theorem sepN {B : Masks m} (hb : Reg B) {i j : Fin m} (hij : i < j)
    (he : (i,j) ∉ B.2) (s : R) (x : G m R) (hx : x.val = 1+s • N i j)
    (hx' : x ∈ H B) : s = 0 := by
  by_contra h
  have hs := support hb hx' (Sum.inr i) (Sum.inl j) (by
    rw [hx,add_sub_cancel_left]
    simp [N,E,Matrix.single_apply,hij.ne,hij.ne',h])
  obtain ⟨a,b,hab,ha,hb'⟩ := hs
  exact he (hb.up a b i j hab ha hb' hij)
end BR