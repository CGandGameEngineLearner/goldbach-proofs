import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass.Parts
import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass.Unique
import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass.Torus

theorem Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass : (by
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
    0 < n →
    (∀ x : Mˣ, (twistSS x.val ↔ Module.End.IsSemisimple (x.val * P).toLin') ∧
      ∀ m : ℕ, 0 < m → d (g^m) = 1 →
        norm m x.val = (x.val * P)^m ∧ (ss (norm m x.val) ↔ twistSS x.val)) ∧
    (∀ b z, IsUnit (tor b z) ∧ twistSS (tor b z)) ∧
    (∀ x : Mˣ, ∃! p : M × M, dec x.val p.1 p.2) ∧
    ∀ (x u s : M) (b : Mˣ) (z : I → kˣ) (v : M),
      dec x u s → (v - 1)^n = 0 →
      v * tor b z = tor b z * act g v → x = v * tor b z →
      u = v ∧ s = tor b z) := by
  classical
  intro k Γ _ _ _ _ n d g I M act P ss norm twistSS dec tor hn
  have h := TJ.properties k Γ n d g
  have ht := TJ.torus k Γ n d g
  have hu := TJ.unique k Γ n d g (fun x => (h x).1)
  refine ⟨h,ht,?_,?_⟩
  · intro x
    obtain ⟨u,s,hdec⟩ := TJ.existsParts k Γ n d g x
    refine ⟨(u.val,s.val),hdec,?_⟩
    intro y hy
    obtain ⟨e,f⟩ := hu x.val y.1 y.2 u.val s.val hy hdec s.isUnit
    exact Prod.ext e f
  · intro x u s b z v hdec hv hc hx
    exact hu x u s v (tor b z) hdec ⟨hv,(ht b z).2,hc,hx⟩ (ht b z).1
