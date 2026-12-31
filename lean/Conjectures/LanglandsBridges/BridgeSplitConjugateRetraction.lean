import Mathlib

theorem Conjectures.LanglandsBridges.BridgeSplitConjugateRetraction : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    ∀ P : M, P * P = P → (∀ i, (1 - P) * A i * P = 0) →
    let D := fun i => P * A i * P + (1 - P) * A i * (1 - P)
    (∃ g : Mˣ, conj g = D) →
    ∃ Q : M, P * Q = Q ∧ Q * P = P ∧ Q * Q = Q ∧ ∀ i, Q * A i = A i * Q) := by
  classical
  intro k _ _ _ n m M A conj P hp h D hg
  obtain ⟨g,hg⟩ := hg
  have ha (i) : P * A i * P = A i * P := by
    have e := h i
    rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at e
    exact e.symm
  have hd (i) : D i = A i - P * A i + A i * P := by
    unfold D
    rw [ha,sub_mul,one_mul,mul_sub,mul_one,sub_mul,ha]
    abel
  have hg' (i) : g.val * A i = D i * g.val := by
    rw [← congrFun hg i]
    unfold conj
    rw [mul_assoc (g.val * _),Units.inv_mul, mul_one]
  let H := fun (B : Fin m → M) => {X : M | P * X = X ∧ ∀ i, X * B i = A i * X}
  let S := fun B => (⟨⟨⟨H B, by
    intro x y hx hy
    exact ⟨by rw [mul_add,hx.1,hy.1],fun i => by rw [add_mul,hx.2,hy.2,mul_add]⟩⟩,
    by exact ⟨mul_zero _,fun i => by rw [zero_mul,mul_zero]⟩⟩,
    by
      intro c x hx
      exact ⟨by rw [mul_smul_comm,hx.1],fun i => by rw [smul_mul_assoc,hx.2,mul_smul_comm]⟩⟩ : Submodule k M)
  let F := LinearMap.mulRight k P
  let X := S A
  let Y := S D
  have hxy : Module.finrank k Y ≤ Module.finrank k X := by
    let l : Y →ₗ[k] X := ((LinearMap.mulRight k g.val).comp Y.subtype).codRestrict X (by
      intro y
      change P * (y.val * g.val) = _ ∧ ∀ i, y.val * g.val * A i = A i * (y.val * g.val)
      exact ⟨by rw [← mul_assoc,y.property.1]; rfl,fun i => by rw [mul_assoc,hg',← mul_assoc,y.property.2,mul_assoc]⟩)
    apply LinearMap.finrank_le_finrank_of_injective (f := l)
    intro x y e
    exact Subtype.ext (g.isUnit.mul_left_inj.mp (congrArg Subtype.val e))
  have hk : X ⊓ LinearMap.ker F ≤ Y ⊓ LinearMap.ker F := by
    rintro x ⟨hx,hz⟩
    change x * P = 0 at hz
    exact ⟨⟨hx.1, fun i => by rw [hd,mul_add,mul_sub,← mul_assoc x P,hz,zero_mul,
      ← mul_assoc x (A i),hx.2,mul_assoc,hz,mul_zero,sub_zero]; simp⟩,hz⟩
  have hm : X.map F ≤ Y.map F := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x * P, ⟨by rw [← mul_assoc,hx.1],fun i => ?_⟩,by change x*P*P=x*P; rw [mul_assoc,hp]⟩
    rw [mul_assoc,hd,mul_add,mul_sub,← mul_assoc P P,hp,sub_self,zero_add,← mul_assoc P,ha,
      ← mul_assoc,hx.2,mul_assoc]
  have he : X.map F = Y.map F := by
    have hsup : X ⊔ LinearMap.ker F = Y ⊔ LinearMap.ker F := by
      apply Submodule.eq_of_le_of_finrank_le
      · simpa only [Submodule.comap_map_eq] using Submodule.comap_mono (f := F) hm
      have a := Submodule.finrank_sup_add_finrank_inf_eq X (LinearMap.ker F)
      have b := Submodule.finrank_sup_add_finrank_inf_eq Y (LinearMap.ker F)
      have c := Submodule.finrank_mono hk
      omega
    simpa [show Submodule.map F (LinearMap.ker F) = ⊥ from le_bot_iff.mp (by rintro _ ⟨x,hx,rfl⟩; exact hx)] using congrArg (Submodule.map F) hsup
  have pm : P ∈ Y := by
    exact ⟨hp,fun i => by rw [hd,mul_add,mul_sub,← mul_assoc P P,hp,sub_self,zero_add,← mul_assoc P,ha]⟩
  obtain ⟨Q,hq,e⟩ := show P ∈ X.map F by rw [he]; exact ⟨P,pm,hp⟩
  change Q * P = P at e
  exact ⟨Q,hq.1,e,by rw [← hq.1,mul_assoc P Q,← mul_assoc Q P,e,hq.1,hq.1],hq.2⟩
