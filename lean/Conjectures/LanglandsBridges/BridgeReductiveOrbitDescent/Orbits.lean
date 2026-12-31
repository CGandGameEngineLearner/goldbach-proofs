import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Principal
import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Stable

noncomputable section
namespace ODesc
open MvPolynomial
variable {k σ τ : Type} [Field k] {n m : ℕ}

theorem cz {S : Set (τ → k)} {T : Set (σ → k)} {x : τ → k}
    (w : σ → MvPolynomial τ k)
    (hs : ∀ y ∈ S, (fun i => eval y (w i)) ∈ T) (ht : Zcl S x) :
    Zcl T (fun i => eval x (w i)) := by
  intro p hp
  have he (y : τ → k) : eval y (bind₁ w p) = eval (fun i => eval y (w i)) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q h g => simp [h, g]
    | mul_X p i h => simp [h]
  rw [← he]
  apply ht
  intro y hy
  rw [he]
  exact hp _ (hs _ hy)

omit [Field k] in
theorem tupInj : Function.Injective (tup (k := k) (n := n) (m := m)) := by
  intro x y h
  funext i
  ext a b
  exact congrFun h (i,a,b)

theorem actMult (g u : (Mat k n)ˣ) (A : Fin m → Mat k n) :
    conjT g (conjT u A) = conjT (g*u) A := by
  funext i
  simp [conjT, mul_assoc]

theorem actOne (A : Fin m → Mat k n) : conjT 1 A = A := by
  funext i
  simp [conjT]

theorem selfMem (H : Subgroup (Mat k n)ˣ) (A : Fin m → Mat k n) :
    tup A ∈ orb H A := ⟨1,congrArg tup (actOne A)⟩

theorem stay {H : Subgroup (Mat k n)ˣ} (g : H) (A B : Fin m → Mat k n)
    (h : tup B ∈ orb H A) : tup (conjT g.val B) ∈ orb H A := by
  obtain ⟨u,hu⟩ := h
  rw [← tupInj hu, actMult]
  exact ⟨g*u,rfl⟩

theorem cAct {H : Subgroup (Mat k n)ˣ} (g : H) (A B : Fin m → Mat k n)
    (h : Zcl (orb H A) (tup B)) : Zcl (orb H A) (tup (conjT g.val B)) := by
  let w : TX n m → MvPolynomial (TX n m) k := fun i =>
    ∑ z, (∑ y, C (g.val.val i.2.1 y) * X (i.1,y,z)) * C ((↑(g.val⁻¹) : Mat k n) z i.2.2)
  have hw (Y : Fin m → Mat k n) :
      (fun i => eval (tup Y) (w i)) = tup (conjT g.val Y) := by
    funext i
    simp [w, tup, conjT, Matrix.mul_apply]
  rw [← hw]
  apply cz w _ h
  rintro _ ⟨u, rfl⟩
  rw [hw, actMult]
  exact ⟨g*u, rfl⟩

theorem point {S : Set (σ → k)} {x} (h : Zcl S x) (p : MvPolynomial σ k) (hp : eval x p ≠ 0) :
    ∃ y ∈ S, eval y p ≠ 0 := by
  by_contra! hn
  exact hp (h p hn)

theorem meet {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ)
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (A B : Fin m → Mat k n) (h : Zcl (orb H A) (tup B))
    (hh : ∃ p : MvPolynomial (TX n m) k, eval (tup B) p ≠ 0 ∧
      ∀ y ∈ orb H A, eval y p ≠ 0 → Zcl (orb H B) y) : tup B ∈ orb H A := by
  obtain ⟨p,hp,hg⟩ := hh
  obtain ⟨y,hy,hn⟩ := point h p hp
  have hk := hg y hy hn
  obtain ⟨g,rfl⟩ := hy
  have hrev := cAct g⁻¹ _ _ hk
  rw [actMult, Subgroup.coe_inv, inv_mul_cancel, actOne] at hrev
  obtain ⟨f,hf,hk'⟩ := principal H hc A
  obtain ⟨_,⟨u,rfl⟩,hfu⟩ := point hrev f hf
  have hfin := stay u⁻¹ _ _ (hk' _ (cAct u _ _ h) hfu)
  rwa [actMult, Subgroup.coe_inv, inv_mul_cancel, actOne] at hfin

end ODesc
