import New.Derivatives.Vacuum.PhysicalThetaTransport
import Lib.Adelic.Adeles.StrongApproximation

/-! # Order-zero readings supported on a set of finite places -/

noncomputable section

open New New.Space New.stdLattice NumberField Matrix

namespace ERH.PhysicalTransport

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]

/-- A nonempty set of finite places suffices to separate automorphic theta
vectors by their order-zero readings. Strong approximation supplies the
archimedean and the omitted finite coordinates via rational translations. -/
theorem eq_of_theta_finVec_on_places {S : Set (FinPlace E)} (hS : S.Nonempty)
    {f g : 𝒮 V} (h : ∀ x : n → 𝔸f E, V.θ (V.ϱ (finVec (idem S • x)) f) =
      V.θ (V.ϱ (finVec (idem S • x)) g)) : f = g := by
  apply Space.data_ext
  have hd : DenseRange fun p : n → E × 𝔸 E ↦
      fun i ↦ toAdele (p i).1 + Exchange.idemAdele S * (p i).2 :=
    DenseRange.piMap fun _ ↦ strong_approximation hS
  apply hd.eq
  intro p
  let γ := fun i ↦ (p i).1
  let y : n → 𝔸f E := fun i ↦ (WeilData.α (E := E)).inv * (p i).2.2
  let z := finVec (idem S • y)
  have hm : (fun i ↦ toAdele (p i).1 + Exchange.idemAdele S * (p i).2) = V.vecAtPoint γ + z := by
    funext i
    refine Prod.ext ?_ ?_
    · simp [γ, z, finVec, Space.vecAtPoint, IsStd.point_eq_one]
    · simp [γ, z, y, finVec, Space.vecAtPoint, IsStd.point_eq_one, mul_left_comm (WeilData.α (E := E)).val]
  rw [hm]
  apply mul_left_cancel₀ (Heisenberg.beta_ne_zero (V.vecAtPoint γ) z)
  rw [V.apply_vecAtPoint_add, V.apply_vecAtPoint_add]
  simpa only [V.theta_rho] using h y

omit [V.IsStd] in
private theorem twist_reading_translate {u : 𝔸f E} (hu : star u * u = 1)
    {f g : 𝒮 V} (h : ∀ x : n → 𝔸f E, V.θ (V.ϱ (finVec x) f) = V.θ (V.ϱ (finVec (u • x)) g))
    (z x : n → 𝔸f E) : V.θ (V.ϱ (finVec x) (V.ϱ (finVec z) f)) =
      V.θ (V.ϱ (finVec (u • x)) (V.ϱ (finVec (u • z)) g)) := by
  have he : star (u • z) ⬝ᵥ u • x = star z ⬝ᵥ x := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hu, one_mul]
  rw [V.rho_finVec_rho_finVec, V.rho_finVec_rho_finVec, he, map_smul, map_smul, ← smul_add, h]

omit [V.IsStd] in
private theorem rho_finVec_comm (x y : n → 𝔸f E) (f : 𝒮 V) :
    V.ϱ (finVec x) (V.ϱ (finVec y) f) =
      selfDualAddChar E (star y ⬝ᵥ x) • V.ϱ (finVec y) (V.ϱ (finVec x) f) := by
  let H := finHeisenberg E n
  have hsq : H.β x y ^ 2 = selfDualAddChar E (star y ⬝ᵥ x) := by
    simp [H, finHeisenberg, sq, ← AddChar.map_add_eq_mul, ← two_mul, ← mul_assoc, two_mul_half]
  rw [V.rho_finVec_rho_finVec, V.rho_finVec_rho_finVec, add_comm y x, smul_smul, ← hsq]
  change H.β x y • _ = (H.β x y ^ 2 * H.β y x) • _
  rw [sq, mul_assoc, Heisenberg.beta_mul_beta, mul_one]

/-- An idele acting trivially at one finite place cannot reindex order-zero
readings of a nonzero vector by a different unitary action. This holds for
arbitrary vectors and involves no comparison of archimedean jet scales. -/
theorem unitary_eq_one_of_theta_finVec {E : Type} [Field E] [CMType E] [WeilData E]
    (V : Space E Unit 1) [V.IsStd] {f g : 𝒮 V} (hf : f ≠ 0)
    {u : 𝔸f E} (hu : star u * u = 1) {S : Set (FinPlace E)} (hS : S.Nonempty)
    (hfix : u * idem S = idem S)
    (h : ∀ x : Unit → 𝔸f E, V.θ (V.ϱ (finVec x) f) = V.θ (V.ϱ (finVec (u • x)) g)) : u = 1 := by
  have eqv {f g : 𝒮 V}
      (k : ∀ x : Unit → 𝔸f E, V.θ (V.ϱ (finVec x) f) = V.θ (V.ϱ (finVec (u • x)) g)) : f = g := by
    apply eq_of_theta_finVec_on_places V hS
    intro x
    simpa only [← mul_smul, hfix] using k (idem S • x)
  have hg := eqv h
  subst g
  have eq1 (z : Unit → 𝔸f E) := eqv (twist_reading_translate V hu h z)
  have eq2 (z y : Unit → 𝔸f E) := eqv (twist_reading_translate V hu (twist_reading_translate V hu h y) z)
  have hc (z y : Unit → 𝔸f E) : selfDualAddChar E (star y ⬝ᵥ z) =
      selfDualAddChar E (star y ⬝ᵥ (u • z)) := by
    have he := eq2 z y
    rw [← eq1 y, rho_finVec_comm V z y, rho_finVec_comm V (u • z) y, ← eq1 z] at he
    apply smul_left_injective ℂ _ he
    intro hv
    apply hf
    apply norm_eq_zero.mp
    rw [← V.heisenbergRep.norm_map (finVec z), ← V.heisenbergRep.norm_map (finVec y), hv, norm_zero]
  apply eq_of_sub_eq_zero
  apply eq_zero_of_forall_mul_integral
  intro a
  apply (forall_selfDualAddChar_mul_eq_one_iff _).1
  intro b _
  have he := hc (fun _ ↦ a) (fun _ ↦ star b)
  change selfDualAddChar E _ = selfDualAddChar E _ at he
  simp only [dotProduct, Fintype.sum_unique, Pi.star_apply, star_star, Pi.smul_apply, smul_eq_mul] at he
  have harg : a * (u - 1) * b = b * (u * a) - b * a := by ring
  rw [harg, AddChar.map_sub_eq_div, he]
  exact div_self (norm_ne_zero_iff.mp (by rw [norm_selfDualAddChar]; exact one_ne_zero))

/-- A sign on a conjugate pair of places gives a nontrivial unitary idele
which is the identity on a nonempty set of finite places. -/
theorem exists_unitary_fix_places_ne_one (E : Type) [Field E] [CMType E] :
    ∃ (u : unitary (𝔸f E)) (S : Set (FinPlace E)), S.Nonempty ∧ u.val * idem S = idem S ∧ u.val ≠ 1 := by
  classical
  let w : FinPlace E := Classical.arbitrary _
  let S := ({w} : Set (FinPlace E)).conjClosure
  have hw : w ∈ S := Or.inl rfl
  obtain ⟨v, hv⟩ := (Set.finite_singleton w).conjClosure.infinite_compl.nonempty
  let a : 𝔸f E := 2 * idem S - 1
  have hSstar : star (idem S) = idem S := star_idem_conjClosure
  have hs : star a = a := by simp only [a, star_sub, star_mul', star_ofNat, hSstar, star_one]
  have haa : a * a = 1 := by
    change (2 * idem S - 1) * (2 * idem S - 1) = 1
    linear_combination 4 * idem_mul_self (E := E) S
  refine ⟨⟨a, Unitary.mem_iff.mpr ⟨by simpa only [hs] using haa, by simpa only [hs] using haa⟩⟩, S, ⟨w, hw⟩, ?_, ?_⟩
  · change (2 * idem S - 1) * idem S = idem S
    linear_combination 2 * idem_mul_self (E := E) S
  · intro he
    have hh := congrArg (fun t : 𝔸f E ↦ t v) he
    change (2 : LocField v) * idem S v - 1 = 1 at hh
    rw [idem_apply, ite_eq_right hv] at hh
    norm_num at hh

end ERH.PhysicalTransport
