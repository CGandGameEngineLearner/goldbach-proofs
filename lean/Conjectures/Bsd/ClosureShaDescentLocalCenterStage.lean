import Conjectures.Bsd.LfunctionRational.Part13

/- Uses the verified model automorphism lemmas in the permitted Part13,
   @finn-fengming, commit c653ab980e71f79ef42b93488d9e8bae1dca9a9e,
   CI job_9795c8661776fcdedac503da.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c653ab980e71f79ef42b93488d9e8bae1dca9a9e -/
noncomputable section
open OAI.NumberTheory.RankCircuits
open Polynomial

private theorem restrictAut (K Ω : Type) [Field K] [Field Ω] [CharZero K] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (i : Ω →+* ℂ) (g : ℂ ≃+* ℂ)
    (hg : ∀ x : K, g (i (algebraMap K Ω x)) = i (algebraMap K Ω x)) :
    ∃! σ : Ω ≃ₐ[K] Ω, ∀ y : Ω, i (σ y) = g (i y) := by
  classical
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := K)
  have hr (y : Ω) : ∃ z : Ω, i z = g (i y) := by
    obtain ⟨p,hp,hy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) y
    let q := p.map (algebraMap K Ω)
    have hq : q ≠ 0 := Polynomial.map_ne_zero hp
    have hqy : q.eval y = 0 := by simpa only [q,eval_map_algebraMap] using hy
    have he : g.toRingHom.comp (i.comp (algebraMap K Ω)) = i.comp (algebraMap K Ω) :=
      RingHom.ext hg
    have hmap : (q.map i).map g.toRingHom = q.map i := by
      simp only [q,Polynomial.map_map,he]
    have hroot : (q.map i).IsRoot (g (i y)) := by
      change (q.map i).eval (g (i y)) = 0
      rw [←hmap]
      change ((q.map i).map g.toRingHom).eval (g.toRingHom (i y)) = 0
      rw [Polynomial.eval_map_apply,Polynomial.eval_map_apply,hqy,map_zero,map_zero]
    exact (IsAlgClosed.splits q).mem_range_of_isRoot hq hroot
  choose s hs using hr
  let f : Ω →ₐ[K] Ω := {
    toFun := s
    map_one' := i.injective (by simp [hs])
    map_zero' := i.injective (by simp [hs])
    map_mul' x y := i.injective (by rw [hs,map_mul,map_mul,map_mul,hs,hs])
    map_add' x y := i.injective (by rw [hs,map_add,map_add,map_add,hs,hs])
    commutes' x := i.injective ((hs (algebraMap K Ω x)).trans (hg x)) }
  let σ := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  refine ⟨σ,hs,?_⟩
  intro τ hτ
  ext y
  apply i.injective
  exact (hτ y).trans (hs y).symm

theorem Conjectures.Bsd.ClosureShaDescentLocalCenterStage : ∀ (p : Nat.Primes) [Fact p.val.Prime],
  (∀ (K Ω : Type) [Field K] [Field Ω] [CharZero K] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω]
    (i : Ω →+* ℂ) (g : (ℂ ≃+* ℂ)),
    (∀ x : K, g (i (algebraMap K Ω x)) = i (algebraMap K Ω x)) →
    ∃! σ : Ω ≃ₐ[K] Ω, ∀ y : Ω, i (σ y) = g (i y)) ∧
  (∀ (E : OAI.NumberTheory.RankCircuits.EC.Model) (c : (ℂ ≃+* ℂ) → OAI.NumberTheory.RankCircuits.EC.Pt),
    (∀ g h : (ℂ ≃+* ℂ), c (g * h) = c g + E.auto g (c h)) →
    (c 1 = 0 ∧ ∀ (g h : (ℂ ≃+* ℂ)) (P : OAI.NumberTheory.RankCircuits.EC.Pt),
      E.auto g (E.auto h P + c h) + c g = E.auto (g * h) P + c (g * h)) ∧
    (∀ (e₀ : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (P₀ : OAI.NumberTheory.RankCircuits.EC.Pt),
      (∀ g : (ℂ ≃+* ℂ), (∀ x : Padic p.val, g (e₀.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) = e₀.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) →
        E.auto g P₀ + c g = P₀) →
      ∃ ctr : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p) → OAI.NumberTheory.RankCircuits.EC.Pt,
        ctr e₀ = P₀ ∧
        (∀ e, ctr e = E.auto (e₀.trans e.symm) P₀ + c (e₀.trans e.symm)) ∧
        (∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)), E.auto g (ctr (g.trans e)) + c g = ctr e) ∧
        (∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)), (∀ x : Padic p.val, g (e.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) = e.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) → E.auto g (ctr e) + c g = ctr e) ∧
        (∀ ctr' : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p) → OAI.NumberTheory.RankCircuits.EC.Pt,
          ctr' e₀ = P₀ → (∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)), E.auto g (ctr' (g.trans e)) + c g = ctr' e) → ctr' = ctr)) ∧
    (∀ ctr ctr' : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p) → OAI.NumberTheory.RankCircuits.EC.Pt,
      (∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)), E.auto g (ctr (g.trans e)) + c g = ctr e) → (∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)), E.auto g (ctr' (g.trans e)) + c g = ctr' e) →
      (∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)),
        E.auto g (ctr (g.trans e) - ctr' (g.trans e)) = ctr e - ctr' e) ∧
      ((∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)), (∀ x : Padic p.val, g (e.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) = e.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) → E.auto g (ctr e) + c g = ctr e) → (∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)), (∀ x : Padic p.val, g (e.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) = e.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) → E.auto g (ctr' e) + c g = ctr' e) →
        ∀ (e : (ℂ ≃+* OAI.NumberTheory.RankCircuits.Cp p)) (g : (ℂ ≃+* ℂ)),
          (∀ x : Padic p.val, g (e.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) = e.symm (algebraMap (Padic p.val) (OAI.NumberTheory.RankCircuits.Cp p) x)) → E.auto g (ctr e - ctr' e) = ctr e - ctr' e))) := by
  intro p _
  constructor
  · exact restrictAut
  · intro E c hc
    have c1 : c 1 = 0 := by
      have h := hc 1 1
      rw [one_mul,E.auto_one] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have comp (g h : ℂ ≃+* ℂ) (P : EC.Pt) :
        E.auto g (E.auto h P + c h) + c g = E.auto (g*h) P + c (g*h) := by
      rw [map_add,E.auto_mul,hc]
      abel
    refine ⟨⟨c1,comp⟩,?_,?_⟩
    · intro e₀ P₀ hfixed
      let u (e : ℂ ≃+* Cp p) := e₀.trans e.symm
      let A (g : ℂ ≃+* ℂ) (P : EC.Pt) := E.auto g P + c g
      let ctr (e : ℂ ≃+* Cp p) := A (u e) P₀
      have mulA (g h : ℂ ≃+* ℂ) (P : EC.Pt) : A g (A h P) = A (g*h) P := comp g h P
      have hu0 : u e₀ = 1 := by ext x; simp [u]
      have hut (e : ℂ ≃+* Cp p) (g : ℂ ≃+* ℂ) : g * u (g.trans e) = u e := by
        ext x
        change g (g.symm (e.symm (e₀ x))) = e.symm (e₀ x)
        exact g.apply_symm_apply _
      have huu (e : ℂ ≃+* Cp p) : (u e).trans e = e₀ := by
        ext x
        simp [u]
      refine ⟨ctr,?_,fun e => rfl,?_,?_,?_⟩
      · change A (u e₀) P₀ = P₀
        rw [hu0]; simp [A,c1]
      · intro e g
        change A g (A (u (g.trans e)) P₀) = A (u e) P₀
        rw [mulA,hut]
      · intro e g hg
        let k := (u e).trans (g.trans (u e).symm)
        have hk (x : Padic p.val) :
            k (e₀.symm (algebraMap (Padic p.val) (Cp p) x)) =
              e₀.symm (algebraMap (Padic p.val) (Cp p) x) := by
          apply (u e).injective
          change (u e) ((u e).symm (g ((u e) (e₀.symm _)))) = _
          rw [RingEquiv.apply_symm_apply]
          simpa [u] using hg x
        have hkU : g * u e = u e * k := by
          ext x
          change g (u e x) = u e ((u e).symm (g (u e x)))
          simp
        change A g (A (u e) P₀) = A (u e) P₀
        rw [mulA,hkU,←mulA]
        exact congrArg (A (u e)) (hfixed k hk)
      · intro ctr' h0 hcov
        funext e
        have h := hcov e (u e)
        rw [huu,h0] at h
        exact h.symm
    · intro ctr ctr' h h'
      constructor
      · intro e g
        rw [map_sub,←h e g,←h' e g]
        abel
      · intro hf hf' e g hg
        rw [map_sub]
        calc
          _ = (E.auto g (ctr e) + c g) - (E.auto g (ctr' e) + c g) := by abel
          _ = _ := by rw [hf e g hg,hf' e g hg]
