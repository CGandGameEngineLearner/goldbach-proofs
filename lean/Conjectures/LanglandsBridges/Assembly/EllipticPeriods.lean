import Conjectures.LanglandsBridges.Assembly.EllipticFixed
import Conjectures.LanglandsBridges.Assembly.SiegelCuspLift
namespace V1Assembly
open LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
set_option maxHeartbeats 3900000
variable {H Δ L V G D : Type} [Group H] [Group Δ] [Group L] {α : Δ →* MulAut H}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Γ : Subgroup G}

noncomputable def tupleDet {n : ℕ} (a : Fin n → ℂ) (y : Fin n → Module.End ℂ V) : ℂ :=
  LinearMap.det (∑ i, a i • (y i - 1))

noncomputable def constantTermMap (d : RadicalData Γ) :
    locallyConstantQuotient Γ →ₗ[ℂ] (G → ℂ) :=
  LinearMap.pi (fun g => d.period.termMap g)

def ExcursionPeriods (ρ : L →* SemidirectProduct H Δ α) (A : ReducedAction α V)
    (d : D → RadicalData Γ) (f : G → ℂ) : Prop :=
  ∃ (B : Type) (_ : AddCommGroup B) (_ : Module ℂ B)
    (u : B →ₗ[ℂ] locallyConstantQuotient Γ) (v : B),
    (u v).val = f ∧
    ∀ (n : ℕ) (w : Fin n → L) (a : Fin n → ℂ),
    ∃ T : Module.End ℂ B,
      (∃ r : ℕ, ((T - tupleDet a (fun i => A.ad (ρ (w i))) • (1 : Module.End ℂ B)) ^ r) v = 0) ∧
      ∀ j : D, let ct := (constantTermMap (d j)).comp u
      ∃ S : Module.End ℂ (G → ℂ),
        (∀ x, ct (T x) = S (ct x)) ∧
        ∃ (m : ℕ) (F : ℕ → Submodule ℂ (G → ℂ)),
          F 0 = ⊥ ∧ ct v ∈ F m ∧
          ∀ k < m, ∀ h ∈ F (k+1), ∃ (y : Fin n → SemidirectProduct H Δ α) (x : V),
            x ≠ 0 ∧ (∀ i (t : ℂ), A.exp (t • x) * y i = y i * A.exp (t • x)) ∧
            S h - tupleDet a (fun i => A.ad (y i)) • h ∈ F k

theorem ellipticPeriods (ρ : L →* SemidirectProduct H Δ α) (he : Elliptic ρ)
    (A : ReducedAction α V) (semi : SplitAction (A.ad.comp ρ))
    (d : D → RadicalData Γ) (f : G → ℂ) (data : ExcursionPeriods ρ A d f) :
    ∀ i, (d i).period.term f = 0 := by
  classical
  obtain ⟨B,ab,mb,u,v,eq,law⟩ := data
  obtain ⟨n,w,a,_,one,inv,kill,sep⟩ :=
    BridgeV2ExcursionDeterminantSeparator L V (A.ad.comp ρ) semi (ellipticFixed ρ he A)
  obtain ⟨T,target,boundary⟩ := law n w a
  intro i
  let ct := (constantTermMap (d i)).comp u
  obtain ⟨S,inter,m,F,h₀,top,step⟩ := boundary i
  have down (k) (hk : k < m) (h) (hh : h ∈ F (k+1)) : S h ∈ F k := by
    obtain ⟨y,x,nz,comm,hstep⟩ := step k hk h hh
    have hkill : tupleDet a (fun j => A.ad (y j)) = 0 :=
      kill _ ⟨x,nz,fun j => (A.fixed _ _).mpr (comm j)⟩
    rwa [hkill,zero_smul,sub_zero] at hstep
  have nil (k) (hk : k ≤ m) (h) (hh : h ∈ F k) : (S ^ k) h = 0 := by
    induction k generalizing h with
    | zero => rw [h₀] at hh; exact hh
    | succ k ih =>
      rw [pow_succ,mul_apply_eq_comp]
      exact ih (by omega) _ (down _ hk _ hh)
  have zero : ct v = 0 := by
    by_cases hm : m = 0
    · rw [hm,h₀] at top
      exact top
    by_cases z : ct v = 0
    · exact z
    obtain ⟨y,x,nz,comm,_⟩ := step (m-1) (by omega) (ct v)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact top)
    have fixed : ∃ x : V, x ≠ 0 ∧ ∀ j, A.ad (y j) x = x :=
      ⟨x,nz,fun j => (A.fixed _ _).mpr (comm j)⟩
    refine sep B (G → ℂ) T ct S v (fun j => A.ad (y j)) inter fixed target ⟨m,?_⟩
    rw [kill _ fixed,zero_smul,sub_zero]
    exact nil m le_rfl _ top
  rw [← eq]
  exact zero
#print axioms BridgeV2ExcursionDeterminantSeparator
#print axioms ellipticPeriods
end V1Assembly
