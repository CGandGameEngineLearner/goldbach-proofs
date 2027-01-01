import Conjectures.LanglandsBridges.V4ParabolicWindowSymbolTransfer.Polynomial
namespace PWS
open MvPolynomial
variable {I P W : Type} [Group P] [AddCommGroup W] [Module ℂ W]
    [Module (MvPolynomial I ℂ) W] [IsScalarTower ℂ (MvPolynomial I ℂ) W]

theorem window {ι : I → Type} [∀ i, Fintype (ι i)] (r : ∀ i, ι i → P) (c : I → ℂ)
    (w : ℕ → P → W) (F : P → ℂ) (h1 : F 1 = 1)
    (hx : ∀ m : ℕ, ∀ i x, (X i : MvPolynomial I ℂ) • w m x = ∑ a, w m (x*r i a))
    (hs : ∀ i x, (∑ a, F (x*r i a)) = c i * F x)
    (he : ∀ T : Finset P, ∃ m : ℕ, ∃ η : Module.Dual ℂ W,
      ∀ x∈T, η (w m x) = F x) :
    ∀ T : Finset I, ∀ N : ℕ, ∃ m : ℕ, ∃ η : Module.Dual ℂ W,
      ∀ p q : MvPolynomial I ℂ, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ 0 →
        η ((p*q) • w m 1) = aeval c (p*q) := by
  classical
  intro T N
  obtain ⟨s,h⟩ := finiteExponents T N
  choose t ht using fun d : I →₀ ℕ => word r c w F hx hs (monomial d 1) 1
  obtain ⟨m,η,hη⟩ := he (s.biUnion t)
  refine ⟨m,η,fun p q hp hn hq => ?_⟩
  have sc (a : ℂ) (r : MvPolynomial I ℂ) (hr : η (r • w m 1) = aeval c r) :
      η ((C a * r) • w m 1) = aeval c (C a * r) := by
    have hc : (C a : MvPolynomial I ℂ) • (r • w m 1) = a • (r • w m 1) :=
      algebraMap_smul (MvPolynomial I ℂ) _ _
    rw [mul_smul,hc,map_smul η a,hr,smul_eq_mul,map_mul,aeval_C]
    rfl
  have hmono (d : I →₀ ℕ) (hd : d ∈ p.support) :
      η (monomial d (p.coeff d) • w m 1) = aeval c (monomial d (p.coeff d)) := by
    have hd' := ht d m η fun x hx => hη x (Finset.mem_biUnion.mpr ⟨d,h p hp hn hd,hx⟩)
    rw [h1,mul_one] at hd'
    simpa only [C_mul_monomial,mul_one] using sc (p.coeff d) _ hd'
  rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hq),mul_comm]
  apply sc
  rw [p.as_sum,Finset.sum_smul,map_sum,map_sum]
  exact Finset.sum_congr rfl hmono

theorem eigen [Module.Finite (MvPolynomial I ℂ) W] (c : I → ℂ) (w : ℕ → W)
    (ht : ∀ T : Finset I, ∀ N : ℕ, ∃ m : ℕ, ∃ η : Module.Dual ℂ W,
      ∀ p q : MvPolynomial I ℂ, p.vars ⊆ T → p.totalDegree ≤ N → q.totalDegree ≤ 0 →
        η ((p*q) • w m) = aeval c (p*q)) :
    ∃ e : Module.Dual ℂ W, e ≠ 0 ∧ ∀ p : MvPolynomial I ℂ, ∀ v : W,
      e (p • v) = aeval c p * e v := by
  classical
  have ann (p : MvPolynomial I ℂ) (hp : ∀ v : W, p • v = 0) : aeval c p = 0 := by
    obtain ⟨m,η,h⟩ := ht p.vars p.totalDegree
    have hz := h p 1 (Finset.Subset.refl _) le_rfl (by simp)
    rw [mul_one,hp,map_zero] at hz
    exact hz.symm
  let K := RingHom.ker (aeval c : MvPolynomial I ℂ →ₐ[ℂ] ℂ).toRingHom
  let U : Submodule (MvPolynomial I ℂ) W := K • (⊤ : Submodule (MvPolynomial I ℂ) W)
  have hn : U ≠ ⊤ := by
    intro h
    obtain ⟨p,hp,hv⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      K (⊤ : Submodule (MvPolynomial I ℂ) W) Module.Finite.fg_top h.ge
    change aeval c (p - 1) = 0 at hp
    rw [map_sub,map_one,ann p (fun v => hv v trivial),zero_sub] at hp
    exact neg_ne_zero.mpr one_ne_zero hp
  obtain ⟨e,he,ker⟩ := (U.restrictScalars ℂ).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr (fun h => hn ((Submodule.restrictScalars_eq_top_iff ℂ _ _).mp h)))
  refine ⟨e,he,fun p v => ?_⟩
  have hv : (p - algebraMap ℂ (MvPolynomial I ℂ) (aeval c p)) • v ∈ U := by
    refine Submodule.smul_mem_smul ?_ (Submodule.mem_top)
    change aeval c (p - algebraMap ℂ (MvPolynomial I ℂ) (aeval c p)) = 0
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hz := LinearMap.mem_ker.mp (ker hv)
  rw [sub_smul,IsScalarTower.algebraMap_smul,map_sub,map_smul e (aeval c p : ℂ) v,smul_eq_mul] at hz
  exact sub_eq_zero.mp hz
end PWS