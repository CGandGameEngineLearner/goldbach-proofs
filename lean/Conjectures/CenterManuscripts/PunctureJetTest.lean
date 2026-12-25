import Mathlib

set_option maxHeartbeats 1100000 in
theorem Conjectures.CenterManuscripts.PunctureJetTest : (
by
  classical
  exact ∀ (K : Type) [Field K] (B : Finset ℕ), (∀ p ∈ B, 0 < p) → let T := (RatFunc.X : RatFunc K); let L := Algebra.adjoin ℤ (({T} : Set (RatFunc K)) ∪ (fun p : ℕ => (1-T^(2*p))⁻¹) '' (B : Set ℕ)); ∀ (g : Polynomial ℤ) (n : ℕ), ((∃ z : RatFunc K, z ∈ L ∧ Polynomial.aeval T g = T^n*z) ↔ ∀ i < n, (g.coeff i : K) = 0)
) := by
  intro K _ B hb T L g n
  let F := algebraMap (Polynomial K) (RatFunc K)
  have hi : Function.Injective F := RatFunc.algebraMap_injective K
  have hf : F Polynomial.X = T := RatFunc.algebraMap_X
  have he (r : Polynomial ℤ) :
      Polynomial.aeval T r = F (r.map (algebraMap ℤ K)) := by
    rw [← Polynomial.aeval_map_algebraMap K, ← hf]
    exact (Polynomial.aeval_algebraMap_apply (RatFunc K) (Polynomial.X : Polynomial K)
      (r.map (algebraMap ℤ K))).trans (by rw [Polynomial.aeval_X_left_apply])
  constructor
  · rintro ⟨z,hz,eq⟩
    have hh : ∃ a b : Polynomial K, IsCoprime Polynomial.X b ∧ F b * z = F a := by
      clear eq
      induction hz using Algebra.adjoin_induction with
      | mem r hr =>
        rcases hr with h|⟨p,hp,rfl⟩
        · have : r = T := h
          exact ⟨Polynomial.X,1,isCoprime_one_right,by simp [hf,this]⟩
        · let b : Polynomial K := 1 - Polynomial.X ^ (2*p)
          have h0 : b.coeff 0 = 1 := by
            have hn : 0 ≠ 2*p := by have := hb p hp;omega
            simp [b, Polynomial.coeff_X_pow,hn]
          have hn : F b ≠ 0 := fun e => one_ne_zero (α:=K) (by
            rw [hi (e.trans (map_zero F).symm),Polynomial.coeff_zero] at h0
            exact h0.symm)
          refine ⟨1,b,Polynomial.prime_X.coprime_iff_not_dvd.mpr ?_,?_⟩
          · simp [Polynomial.X_dvd_iff,h0]
          · have t : F b = 1-T^(2*p) := by simp [b,hf]
            dsimp only
            rw [← t,mul_inv_cancel₀ hn,map_one]
      | algebraMap r =>
        exact ⟨(r : Polynomial K),1,isCoprime_one_right,by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a,b,hb,ex⟩ := hx
        obtain ⟨c,d,hd,ey⟩ := hy
        refine ⟨a*d+c*b,b*d,hb.mul_right hd,?_⟩
        rw [map_add,map_mul,map_mul,map_mul,← ex,← ey]
        ring
      | mul x y _ _ hx hy =>
        obtain ⟨a,b,hb,ex⟩ := hx
        obtain ⟨c,d,hd,ey⟩ := hy
        refine ⟨a*c,b*d,hb.mul_right hd,?_⟩
        rw [map_mul,map_mul,← ex,← ey]
        ring
    obtain ⟨a,b,hb',h⟩ := hh
    have d : (Polynomial.X : Polynomial K)^n ∣ (g.map (algebraMap ℤ K))*b := by
      refine ⟨a,hi ?_⟩
      rw [map_mul,← he,eq,map_mul,map_pow,hf,← h]
      ring
    have e := (Polynomial.X_pow_dvd_iff.mp (hb'.pow_left.dvd_of_dvd_mul_right d))
    simpa [Polynomial.coeff_map] using e
  · intro hyp
    induction n generalizing g with
    | zero =>
      refine ⟨Polynomial.aeval T g, ?_, by simp⟩
      exact Algebra.adjoin_mono Set.subset_union_left (Polynomial.aeval_mem_adjoin_singleton ℤ T)
    | succ n ih =>
      obtain ⟨z,hz,h⟩ := ih g.divX (fun i hi => by
        rw [Polynomial.coeff_divX]; exact hyp _ (by omega))
      refine ⟨z,hz,?_⟩
      have h0 : (g.coeff 0 : RatFunc K) = 0 := by
        simpa using congrArg (algebraMap K (RatFunc K)) (hyp 0 (Nat.succ_pos n))
      have e := congrArg (Polynomial.aeval T) (Polynomial.X_mul_divX_add g)
      rw [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,h] at e
      have ec : algebraMap ℤ (RatFunc K) (g.coeff 0) = 0 := by simpa using h0
      rw [ec,add_zero] at e
      rw [← e,pow_succ']
      ring
