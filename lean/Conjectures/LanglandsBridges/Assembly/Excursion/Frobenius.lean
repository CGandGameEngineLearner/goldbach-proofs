import Conjectures.LanglandsBridges.Assembly.Excursion.Synthesis

namespace LiuRepair.Cosets
noncomputable section
open LiuPairCount

variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]

def iterate {R : Type} [Monoid R] (F : ℕ → R) : ℕ → R
  | 0 => 1
  | i+1 => F i * iterate F i

/-- Fibres along a closed Frobenius orbit. The return maps are computed, not assumed. -/
structure ClosedPoint (k C : Type) [Field k] [AddCommGroup C] [Module k C]
    (L : Module.Dual k C) (T : Module.End k C) where
  Z : Type
  V : Type
  H : Type
  [av : AddCommGroup V]
  [mv : Module k V]
  [fv : FiniteDimensional k V]
  [ah : AddCommGroup H]
  [mh : Module k H]
  d : ℕ
  F : ℕ → Module.End k H
  U : Z → ℕ → Module.End k V
  A : ℕ → Submodule k (Z → Module.Dual k (Module.End k V))
  Q : ∀ i, A i →ₗ[k] Module.Dual k H
  B : Submodule k (Z → k)
  P : B →ₗ[k] Module.Dual k C
  cr : C →ₗ[k] H
  an : H →ₗ[k] C
  a₀ : B
  δ : Module.End k V
  step : ∀ i, i < d → ∀ b : A (i+1), ∃ a : A i,
    (∀ z M, a.val z M = b.val z (U z i * M)) ∧ ∀ h, Q (i+1) b (F i h) = Q i a h
  create : ∀ a : A 0, ∃ b : B, (∀ z, b.val z = a.val z 1) ∧ ∀ h, Q 0 a (cr h) = P b h
  annihilate : ∃ a : A d, (∀ z M, a.val z M = a₀.val z * LinearMap.trace k V M) ∧
    ∀ h, P a₀ (an h) = Q d a h
  support : ∀ z, a₀.val z ≠ 0 → ∃ u : V ≃ₗ[k] V, ∀ v, iterate (U z) d (u v) = u (δ v)
  pairing : P a₀ = L
  factor : ∀ h, T h = an (iterate F d (cr h))

namespace ClosedPoint
variable {L : Module.Dual k C} {T : Module.End k C} (p : ClosedPoint k C L T)

def value : k :=
  letI := p.av
  letI := p.mv
  letI := p.fv
  LinearMap.trace k p.V p.δ

theorem eigen (h : C) : L (T h) = p.value * L h := by
  let _ := p.av
  let _ := p.mv
  let _ := p.fv
  let _ := p.ah
  let _ := p.mh
  have pull : ∀ i, i ≤ p.d → ∀ b : p.A i, ∃ a : p.A 0,
      (∀ z M, a.val z M = b.val z (iterate (p.U z) i * M)) ∧
      ∀ v, p.Q i b (iterate p.F i v) = p.Q 0 a v := by
    intro i
    induction i with
    | zero =>
      intro _ b
      exact ⟨b,by simp [iterate],by simp [iterate]⟩
    | succ i ih =>
      intro hi b
      obtain ⟨b',hb',hbq⟩ := p.step i hi b
      obtain ⟨a,ha,haq⟩ := ih (Nat.le_of_succ_le hi) b'
      exact ⟨a,fun z M => by rw [ha,hb',iterate,mul_assoc],
        fun v => by rw [iterate,mul_apply_eq_comp,hbq,haq]⟩
  obtain ⟨b,hb,hbq⟩ := p.annihilate
  obtain ⟨a,ha,haq⟩ := pull p.d le_rfl b
  obtain ⟨w,hw,hwq⟩ := p.create a
  have he : w = p.value • p.a₀ := by
    apply Subtype.ext
    funext z
    rw [hw,ha,hb,mul_one]
    change _ = p.value * p.a₀.val z
    by_cases hz : p.a₀.val z = 0
    · simp [hz]
    obtain ⟨u,hu⟩ := p.support z hz
    have hc : iterate (p.U z) p.d = u.conj p.δ := by
      ext v
      simpa using hu (u.symm v)
    rw [hc,LinearMap.trace_conj',mul_comm]
    rfl
  rw [p.pairing] at hbq
  rw [p.factor,hbq,haq,hwq,he,map_smul,p.pairing]
  rfl

end ClosedPoint

#print axioms ClosedPoint.eigen

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {Γ K : Subgroup G} [DiscreteTopology Γ] [CharZero k]
  (ho : IsOpen (K : Set G)) (hk : IsCompact (K : Set G))
  {P : Type} (R : ConstantRows Γ K P)

/-- The functional Hecke equations and their trace eigenvalues are derived from the
closed-point packets, independently from the Weil packets for arbitrary excursions. -/
theorem closed_level [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    {W PiG I D : Type} [Group W] [TopologicalSpace PiG]
    (e : k ≃+* ℂ) (ι : W → PiG) (r : I → ℕ)
    (hr : Reduces R)
    (L : Module.Dual k (tests k (Q Γ K))) (hn : L ≠ 0)
    (t : D → Test G k)
    (frob : ∀ j, ClosedPoint k (tests k (Q Γ K)) L (forward ho hk (t j)))
    (criterion : ∀ b : Q Γ K → k, (∀ j, reverse ho hk (t j) b = (frob j).value • b) → b ∈ cuspAt R k)
    (p : ∀ i, ExcursionPacket k (Fin (r i) → W) (tests k (Q Γ K)) L)
    (A : ∀ i, (Fin (r i) → PiG) → Module.End k (cuspAt R k))
    (c : ∀ i, (Fin (r i) → PiG) → k)
    (hdense : DenseRange ι)
    (hcomm : ∀ i j g h, Function.Commute (A i g) (A j h))
    (hA : ∀ i v x, Continuous (fun g => (A i g v).val x))
    (hc : ∀ i, Continuous (c i))
    (restrictOp : ∀ i w v, Submodule.inclusion (inc R hr) (A i (ι ∘ w) v) =
      (p i).op w (Submodule.inclusion (inc R hr) v))
    (restrictValue : ∀ i w, c i (ι ∘ w) = (p i).value w) :
    density L ≠ 0 ∧ density L ∈ cuspAt R k ∧ (Function.support (density L)).Finite ∧
    (∀ j, reverse ho hk (t j) (density L) = (frob j).value • density L) ∧
    (∃ v, L (Submodule.inclusion (inc R hr) v) ≠ 0) ∧
    (∀ i g v, L (Submodule.inclusion (inc R hr) (A i g v)) = c i g * L (Submodule.inclusion (inc R hr) v)) ∧
    ∃ v : cuspAt R k, v ≠ 0 ∧ ∀ i g, A i g v = c i g • v := by
  exact at_level ho hk R e ι r hr L hn t (fun j => (frob j).value)
    (fun j => (frob j).eigen) criterion p A c hdense hcomm hA hc restrictOp restrictValue

#print axioms closed_level
end
end LiuRepair.Cosets
