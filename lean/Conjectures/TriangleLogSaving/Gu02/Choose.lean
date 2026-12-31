import Conjectures.TriangleLogSaving.Gu02.World
import Conjectures.TriangleLogSaving.Gu02.Balance
import Conjectures.TriangleLogSaving.Gu02.Grow

open Finset
namespace ShiftR

theorem chooseAll (k h n m d e b : ℕ) (w : Stage k h n m d e b) (f : ℕ) (he : e = 8*f)
    (R S Z₀ U₀ : Finset ℕ) (hm : ∀ x ∈ R ∪ S ∪ Z₀, m ≤ x)
    (hr : 100*e*h ≤ (R.image fun x => x % m).card)
    (hs : 1000*e ≤ (S.image fun x => x % m).card)
    (hz : 100*d ≤ (Z₀.image fun x => x % m).card)
    (hu : 100*e*h ≤ (U₀.image fun x => x % m).card)
    (hW : ∀ W : Finset ℕ, W ⊆ S →
      (∀ x ∈ W, ∀ y ∈ W, x % d = y % d → x % e = y % e) → W.card ≤ 3*e) :
    ∃ P Q Z U X : Finset ℕ, P ⊆ S ∧ Q ⊆ S ∧ Z ⊆ Z₀ ∧ U ⊆ U₀ ∧ X ⊆ R ∪ S ∪ Z₀ ∧
      P.card = 3*f ∧ Q.card = 3*f ∧ Z.card = d ∧ U.card+6*f+d = 8*f*h ∧ X.card = 2*f*h ∧
      batch m P Q Z U X ∧ bal d e P Q ∧ asym X := by
  have de := Nat.le_of_dvd w.ep w.dm
  obtain ⟨Z, z, cz, _, sz⟩ := sepAdd m w.mpos ∅ Z₀ d (by simp [Sep])
    (by simp only [card_empty]; omega)
  rw [empty_union] at sz
  obtain ⟨T, t, ct, dt, st⟩ := sepAdd m w.mpos Z S (16*e) sz (by omega)
  obtain ⟨P,Q,p,q,dq,cp,cq,balPQ⟩ := balance T d e (3*f) w.dp w.dm (by omega) (by
    intro W sub hw
    have := hW W (sub.trans t) hw
    omega)
  have ef := w.em
  have fh : 100000*f ≤ f*h := by
    rw [Nat.mul_comm 100000]
    exact Nat.mul_le_mul_left f w.high
  rw [he, mul_assoc, mul_assoc] at hr hu
  obtain ⟨X,x,xr,cx,sx,ax⟩ := finishX m w.mpos (Z ∪ T) R (2*f*h) st
    (by rw [card_union_of_disjoint dt, mul_assoc]; omega)
    (by rw [mul_assoc]; omega)
  have cx' := cx
  rw [mul_assoc] at cx'
  obtain ⟨U,u,cu,iu,au⟩ := apartAdd m X U₀ (8*f*h-(6*f+d)) (by rw [mul_assoc]; omega)
  have sub : X ⊆ R ∪ S ∪ Z₀ := by
    intro a ha
    have := xr ha
    simp only [mem_union] at this ⊢
    rcases this with (ha | ha) | ha
    · exact Or.inr (z ha)
    · exact Or.inl (Or.inr (t ha))
    · exact Or.inl (Or.inl ha)
  have tx : T ⊆ X := subset_union_right.trans x
  refine ⟨P,Q,Z,U,X,p.trans t,q.trans t,z,u,sub,cp,cq,cz,?_,cx,
    ⟨sx,fun a ha => hm a (sub ha),p.trans tx,q.trans tx,subset_union_left.trans x,
      dq,au,iu⟩,balPQ,ax⟩
  rw [cu, mul_assoc]
  omega

end ShiftR
