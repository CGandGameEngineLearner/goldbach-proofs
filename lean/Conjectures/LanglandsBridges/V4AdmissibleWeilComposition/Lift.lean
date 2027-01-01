import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Normal

namespace AC

variable {k K Ω : Type} [Field k] [Field K] [Group Ω] {n : ℕ}

theorem cr_push (ι : k ≃+* K)
    (r : Ω →* (Matrix (Fin n) (Fin n) k)ˣ)
    (s : Ω →* (Matrix (Fin n) (Fin n) K)ˣ)
    (h : ∀ g i j, (s g).val i j = ι ((r g).val i j)) (hr : cr r) : cr s := by
  letI : RingHomInvPair ι.toRingHom ι.symm.toRingHom := RingHomInvPair.of_ringEquiv ι
  letI : RingHomInvPair ι.symm.toRingHom ι.toRingHom := RingHomInvPair.of_ringEquiv_symm ι
  let e : (Fin n → k) ≃ₛₗ[ι.toRingHom] (Fin n → K) :=
    { toFun := fun x i => ι (x i)
      invFun := fun y i => ι.symm (y i)
      left_inv := fun x => funext fun i => ι.symm_apply_apply (x i)
      right_inv := fun y => funext fun i => ι.apply_symm_apply (y i)
      map_add' := fun x y => funext fun i => map_add ι (x i) (y i)
      map_smul' := fun a x => funext fun i => map_mul ι a (x i) }
  let O := Submodule.orderIsoMapComap e
  have he (g : Ω) (x : Fin n → k) : e ((r g).val.mulVec x) = (s g).val.mulVec (e x) := by
    have hM : (s g).val = (r g).val.map ι.toRingHom := Matrix.ext (h g)
    rw [hM]
    exact funext (ι.toRingHom.map_mulVec _ x)
  intro Y hY
  have hY' (g : Ω) (x : Fin n → k) (hx : x ∈ O.symm Y) : (r g).val.mulVec x ∈ O.symm Y := by
    change e ((r g).val.mulVec x) ∈ Y
    rw [he]
    exact hY g (e x) hx
  obtain ⟨Z,hZ,hc⟩ := hr (O.symm Y) hY'
  refine ⟨O Z,?_,?_⟩
  · intro g y hy
    obtain ⟨x,hx,hxy⟩ := Submodule.mem_map.mp hy
    change e x = y at hxy
    exact Submodule.mem_map.mpr ⟨_,hZ g x hx,(he g x).trans (by rw [hxy])⟩
  · simpa only [O.apply_symm_apply] using O.isCompl hc

noncomputable def liftR (ι : k ≃+* ℂ) (r : Ω →* (Matrix (Fin n) (Fin n) k)ˣ) :
    Ω →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (Units.map ι.toRingHom.mapMatrix.toMonoidHom).comp r

set_option maxHeartbeats 400000 in
theorem crLift (ι : k ≃+* ℂ) (r a b : Ω →* (Matrix (Fin n) (Fin n) k)ˣ)
    (hr : cr r) (ha : cr a)
    (hp : ∀ i j, ∃ p : Fin n → MvPolynomial (Bool × Fin n × Fin n) k, ∀ g : Ω,
      (b g).val i j = ∑ z, MvPolynomial.eval
        (fun t => if t.1 then (r g).val t.2.1 t.2.2 else (r g).inv t.2.1 t.2.2)
        (p z) * (a g).val z j)
    (hC : ∀ (R A B : Ω →* (Matrix (Fin n) (Fin n) ℂ)ˣ), cr R → cr A →
      (∀ i j, ∃ p : Fin n → MvPolynomial (Bool × Fin n × Fin n) ℂ, ∀ g : Ω,
        (B g).val i j = ∑ z, MvPolynomial.eval
          (fun t => if t.1 then (R g).val t.2.1 t.2.2 else (R g).inv t.2.1 t.2.2)
          (p z) * (A g).val z j) → cr B) : cr b := by
  apply cr_push ι.symm (liftR ι b) b (fun g i j => (ι.symm_apply_apply _).symm)
  apply hC (liftR ι r) (liftR ι a) (liftR ι b)
    (cr_push ι r _ (fun _ _ _ => rfl) hr) (cr_push ι a _ (fun _ _ _ => rfl) ha)
  intro i j
  obtain ⟨p,hp⟩ := hp i j
  refine ⟨fun z => MvPolynomial.map ι.toRingHom (p z), ?_⟩
  intro g
  change ι.toRingHom ((b g).val i j) = _
  rw [hp, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul, MvPolynomial.map_eval]
  have hh : ι.toRingHom ∘ (fun t : Bool × Fin n × Fin n =>
      if t.1 then (r g).val t.2.1 t.2.2 else (r g).inv t.2.1 t.2.2) =
      (fun t => if t.1 then (liftR ι r g).val t.2.1 t.2.2 else (liftR ι r g).inv t.2.1 t.2.2) := by
    funext t
    rcases t with ⟨_|_,u,v⟩ <;> rfl
  rw [hh]
  rfl

end AC
