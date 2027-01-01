import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass.Base
namespace TJ
open FDJordan Conjectures.LanglandsBridges

theorem properties : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group Γ]
      (n : ℕ) (d : Γ →* Equiv.Perm (Fin n)) (g : Γ),
    let I := Fin n
    let M := Matrix I I k
    let act := fun (h : Γ) (a : M) => Matrix.of fun i j => a (d h⁻¹ i) (d h⁻¹ j)
    let P : M := Matrix.of fun i j => if i = d g j then 1 else 0
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let norm := fun (m : ℕ) (x : M) =>
      ((List.range m).map fun i => act (g^i) x).prod
    let twistSS := fun x => ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧ ss (norm m x)
    let dec := fun x u s : M =>
      (u - 1)^n = 0 ∧ twistSS s ∧ u*s = s*act g u ∧ x = u*s
    let tor := fun (b : Mˣ) (z : I → kˣ) =>
      b.val * Matrix.diagonal (fun i => (z i).val) * act g b.inv
    ∀ x : Mˣ, (twistSS x.val ↔ Module.End.IsSemisimple (x.val * P).toLin') ∧
      ∀ m : ℕ, 0 < m → d (g^m) = 1 →
        norm m x.val = (x.val * P)^m ∧ (ss (norm m x.val) ↔ twistSS x.val)) := by
  classical
  intro k Γ _ _ _ _ n d g I M act P ss norm twistSS dec tor x
  let R := perm k d g
  have hR : R.val = P := perm_eq k d g
  have eq (m : ℕ) (hd : d (g^m) = 1) : norm m x.val = ((x*R)^m).val :=
    rangePower d g x m hd
  have iff' (m : ℕ) (hm : 0 < m) (hd : d (g^m) = 1) :
      ss (norm m x.val) ↔ Module.End.IsSemisimple (x.val * P).toLin' := by
    rw [eq _ hd, ← hR, ← Units.val_mul]
    exact (diag_iff _).trans ⟨ssroot n m (x*R) hm.ne',fun h => ssnat _ h _⟩
  have both : twistSS x.val ↔ Module.End.IsSemisimple (x.val * P).toLin' := by
    constructor
    · rintro ⟨m,hm,hd,hs⟩
      exact (iff' m hm hd).mp hs
    · intro h
      have e : d (g^orderOf (d g)) = 1 := by rw [map_pow,pow_orderOf_eq_one]
      exact ⟨_,orderOf_pos _,e,(iff' _ (orderOf_pos _) e).mpr h⟩
  refine ⟨both,fun m hm hd => ⟨?_, (iff' m hm hd).trans both.symm⟩⟩
  rw [eq m hd,Units.val_pow_eq_pow_val,Units.val_mul,hR]

theorem existsParts : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group Γ]
      (n : ℕ) (d : Γ →* Equiv.Perm (Fin n)) (g : Γ),
    let I := Fin n
    let M := Matrix I I k
    let act := fun (h : Γ) (a : M) => Matrix.of fun i j => a (d h⁻¹ i) (d h⁻¹ j)
    let P : M := Matrix.of fun i j => if i = d g j then 1 else 0
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let norm := fun (m : ℕ) (x : M) =>
      ((List.range m).map fun i => act (g^i) x).prod
    let twistSS := fun x => ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧ ss (norm m x)
    let dec := fun x u s : M =>
      (u - 1)^n = 0 ∧ twistSS s ∧ u*s = s*act g u ∧ x = u*s
    let tor := fun (b : Mˣ) (z : I → kˣ) =>
      b.val * Matrix.diagonal (fun i => (z i).val) * act g b.inv
    ∀ x : Mˣ, ∃ u s : Mˣ, dec x.val u.val s.val) := by
  classical
  intro k Γ _ _ _ _ n d g I M act P ss norm twistSS dec tor x
  let R := perm k d g
  obtain ⟨a,u,hc,he,hs,hu,_⟩ := BridgeCyclicJordanEnvelope k n (x * R)
  let s := a * R⁻¹
  have se : s * R = a := mul_inv_cancel_right _ _
  have hx : x = u * s := by
    refine mul_right_cancel (show x * R = (u * s) * R from ?_)
    rw [mul_assoc, se, he, hc.eq]
  refine ⟨u,s,nilpow hu,?_,?_,congrArg Units.val hx⟩
  · apply ((properties k Γ n d g s).1).mpr
    have h : s.val * P = a.val := by
      rw [show P = R.val from (perm_eq k d g).symm, ← Units.val_mul, se]
    rw [h]
    exact hs
  · have e : u * s = s * (R * u * R⁻¹) := by
      rw [← mul_assoc s, ← mul_assoc s R u, se, hc.eq, mul_assoc u a]
    have ee := congrArg Units.val e
    simp only [Units.val_mul] at ee
    exact ee.trans (congrArg (s.val * ·) (permAct d g u.val))

end TJ
