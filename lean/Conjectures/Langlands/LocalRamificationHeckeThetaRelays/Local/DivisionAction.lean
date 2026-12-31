import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.DivisionField
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Reciprocity

namespace LanglandsBCKit.LocalInterfaces

/-! A finite-level interpolation test for an arithmetic map.
On units the map acts trivially on residues, and a unit fixes a
division point precisely when it is one modulo its annihilator.
The lower exponents and surjectivity onto inertia follow. -/

noncomputable section
namespace LanglandsBCLocal.Local

open ValuativeRel Tower
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [Algebra K E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

structure DivisionAction (r : Kˣ →* (E ≃ₐ[K] E)) (x : ℕ → E) (d : ℕ) : Prop where
  residue : ∀ u ∈ unitLayer K 0, ∀ y : E, valuation E y ≤ 1 → valuation E (r u y - y) < 1
  fixes : ∀ u ∈ unitLayer K 0, ∀ k ≤ d,
    r u (x (d-k)) = x (d-k) ↔ u ∈ unitLayer K (k+1)

namespace DivisionAction

variable [(valuation K).HasExtension (valuation E)] [FiniteDimensional K E] [IsGalois K E]
  {π : K} {x : ℕ → E} {d : ℕ} {r : Kˣ →* (E ≃ₐ[K] E)}
  (c : DivisionField π x d) (a : DivisionAction r x d)

include a c

theorem torsion : TorsionAction r (x 0) d := by
  have sep := separatesInertia c.generation
  have hp := c.orbit.parameter sep
  refine ⟨hp,?_,?_⟩
  · intro u hu
    have hu₀ := unitLayerAnti K (Nat.zero_le _) hu
    apply MonoidHom.mem_ker.mpr
    apply sep
    · intro y hy
      rw [zero_add,pow_one,le_uniformizer_iff]
      exact a.residue u hu₀ y hy
    · simpa only [Nat.sub_self] using (a.fixes u hu₀ d le_rfl).mpr hu
  · intro k hk u hu hn
    have hu₀ := unitLayerAnti K (Nat.zero_le _) hu
    have upper : valuation E (r u (x 0) - x 0) ≤ uniformizer E ^ (residueSize K ^ k) := by
      cases k with
      | zero =>
        rw [pow_zero,pow_one,le_uniformizer_iff]
        exact a.residue u hu₀ _ (hp.le.trans uniformizer_lt_one.le)
      | succ k =>
        have hx := (a.fixes u hu₀ k (Nat.le_of_lt hk)).mpr hu
        have h := c.orbit.meet (r u) (show d-k ≤ d+1 by omega) hx
        rwa [hp,show d+1-(d-k)=k+1 by omega] at h
    apply upper.eq_of_not_lt
    intro he
    exact hn ((a.fixes u hu₀ k hk).mp ((c.orbit.threshold (r u) hk le_rfl
      (pow_lt_pow_right₀ (residueSizeGt K) k.lt_succ_self) hp).mp (smaller _ _ he)))

theorem inertia : lower K E 0 = (unitLayer K 0).map r := by
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨u,hu,rfl⟩ y hy
    rw [zero_add,pow_one,le_uniformizer_iff]
    exact a.residue u hu y hy
  · rw [← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_right,
      (a.torsion c).inertiaKernel,unitLayerIndex,c.ramification.2.1]

end DivisionAction
end LanglandsBCLocal.Local
end

/-! The stabilizer of every point in a primitive division chain has the
same index in inertia as the corresponding congruence subgroup in the
units. Either inclusion therefore proves the entire test. -/

noncomputable section
namespace LanglandsBCLocal.Local

open Tower ValuativeRel MulAction

theorem comparableIndex {W : Type*} [Group W] (A B I : Subgroup W)
    (he : A.relIndex I = B.relIndex I) (hp : 0 < B.relIndex I)
    (h : A ⊓ I ≤ B ⊓ I ∨ B ⊓ I ≤ A ⊓ I) : A ⊓ I = B ⊓ I := by
  have step (S T : Subgroup W) (ht : T ≤ I) (hs : S ≤ T)
      (e : S.relIndex I = T.relIndex I) (l : 0 < T.relIndex I) : S = T := by
    refine le_antisymm hs (Subgroup.relIndex_eq_one.mp ?_)
    apply Nat.eq_of_mul_eq_mul_right l
    rw [Subgroup.relIndex_mul_relIndex S T I hs ht,e,one_mul]
  rcases h with le | le
  · exact step _ _ inf_le_right le (by rwa [Subgroup.inf_relIndex_right,
      Subgroup.inf_relIndex_right]) (by rwa [Subgroup.inf_relIndex_right])
  · exact (step _ _ inf_le_right le (by rw [Subgroup.inf_relIndex_right,
      Subgroup.inf_relIndex_right,he]) (by rw [Subgroup.inf_relIndex_right,he]; exact hp)).symm

variable {K E W : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [Algebra K E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)] [FiniteDimensional K E] [IsGalois K E]
  {π : K} {x : ℕ → E} {d : ℕ} [Group W]

theorem DivisionField.pointIndex (c : DivisionField π x d) {k : ℕ} (hk : k ≤ d) :
    (stabilizer (E ≃ₐ[K] E) (x (d-k))).relIndex (lower K E 0) =
      (unitLayer K (k+1)).relIndex (unitLayer K 0) := by
  let I := lower K E 0
  have h : d-k+k=d := Nat.sub_add_cancel hk
  have sep := separatesInertia c.generation
  have ei := c.orbit.inertia sep
  have et := c.orbit.stabilizerCard I sep ei h
  change (stabilizer I (x (d-k))).index = _
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (stabilizer I (x (d-k))) by
    rw [et]
    exact pow_pos (lt_trans Nat.zero_lt_one (residueSizeGt K)) _)

  rw [Subgroup.index_mul_card,et,unitLayerIndex,TorsionOrbit.orderFactor (K := K) h]
  exact ei

theorem DivisionField.pointTest (c : DivisionField π x d) (I : Subgroup W)
    (f : W →* (E ≃ₐ[K] E)) (r : W →* Kˣ)
    (hf : I.map f = lower K E 0) (hr : I.map r = unitLayer K 0) {k : ℕ} (hk : k ≤ d)
    (h : (∀ w ∈ I, f w (x (d-k)) = x (d-k) → r w ∈ unitLayer K (k+1)) ∨
      (∀ w ∈ I, r w ∈ unitLayer K (k+1) → f w (x (d-k)) = x (d-k))) :
    ∀ w ∈ I, f w (x (d-k)) = x (d-k) ↔ r w ∈ unitLayer K (k+1) := by
  let A := (stabilizer (E ≃ₐ[K] E) (x (d-k))).comap f
  let B := (unitLayer K (k+1)).comap r
  have hi : A.relIndex I = B.relIndex I := by
    unfold A B
    rw [Subgroup.relIndex_comap,Subgroup.relIndex_comap,hf,hr]
    exact c.pointIndex hk
  have hp : 0 < B.relIndex I := by
    unfold B
    rw [Subgroup.relIndex_comap,hr,unitLayerIndex]
    exact Nat.sub_pos_of_lt (pow_lt_pow_right₀ (residueSizeGt K) k.lt_succ_self)
  have he : A ⊓ I = B ⊓ I := by
    apply comparableIndex A B I hi hp
    rcases h with t | t
    · exact Or.inl fun w hw => ⟨t w hw.2 hw.1,hw.2⟩
    · exact Or.inr fun w hw => ⟨t w hw.2 hw.1,hw.2⟩
  exact fun w hw => ⟨fun h => (he.le ⟨h,hw⟩).1,fun h => (he.ge ⟨h,hw⟩).1⟩

end LanglandsBCLocal.Local
end

end LanglandsBCKit.LocalInterfaces
