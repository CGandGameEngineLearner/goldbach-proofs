import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.HeckeOperators
-- SPDX-License-Identifier: Apache-2.0

/-! At level one the roots of normalized Hecke polynomials control
the Fourier coefficients. For holomorphic forms use simultaneous
eigenvectors of the commuting shifts. -/

/-! ## Level One Forms -/

section
/-! A finite-dimensional realization of the holomorphic Petersson rows
at every positive even weight. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Erdos287 Erdos287.MaassPoincare Erdos287.HolomorphicPoincare Erdos287.HolomorphicSieve
open CongruenceSubgroup
open scoped MatrixGroups

lemma level_inclusion : (Gamma1 1 : Subgroup (GL (Fin 2) ℝ)) ≤ Gamma0 1 := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,Gamma0_mem.mpr (Subsingleton.elim ..),rfl⟩

lemma trivial_char (a : ZMod 1) : (1 : DirichletCharacter ℂ 1) a = 1 := by
  rw [Subsingleton.elim a 1,map_one]

/-- The level-one restriction leaves the function and Fourier coefficients unchanged. -/
def asLevelOne {k : ℕ} (F : Forms 1 k) : CuspForm (Gamma1 1) (k:ℤ) where
  toFun := F
  slash_action_eq' g hg := F.slash_action_eq' g (level_inclusion hg)
  holo' := F.holo'
  zero_at_cusps' hc := F.zero_at_cusps' (hc.mono level_inclusion)

theorem level_one : (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  ext g
  change (∃ z : SL(2,ℤ), z ∈ Gamma0 1 ∧ _ = g) ↔ ∃ z : SL(2,ℤ), _ = g
  exact ⟨fun ⟨x,_,r⟩ => ⟨x,r⟩,fun ⟨x,r⟩ => ⟨x,Gamma0_mem.mpr (Subsingleton.elim ..),r⟩⟩

theorem level_one_finite (k : ℕ) : FiniteDimensional ℂ (Forms 1 k) := by
  suffices ∀ (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne], Γ = 𝒮ℒ →
      FiniteDimensional ℂ (CuspForm Γ (k:ℤ)) from this _ level_one
  intro Γ _ h
  subst Γ
  exact FiniteDimensional.of_injective CuspForm.toModularFormₗ CuspForm.toModularFormₗ_injective

def scaleK (k n : ℕ) : ℂ := (↑((n:ℝ)^(((k-1:ℕ):ℝ)/2)):ℂ)

lemma scaleK_mul (k n m : ℕ) : scaleK k (n*m) = scaleK k n * scaleK k m := by
  rw [scaleK,scaleK,scaleK,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Complex.ofReal_mul]

lemma scaleK_sq (k n : ℕ) : scaleK k n ^ 2 = (n:ℂ)^(k-1:ℕ) := by
  rw [scaleK,← Complex.ofReal_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _),Nat.cast_ofNat,
    div_mul_cancel₀ _ two_ne_zero,Real.rpow_natCast,
    Complex.ofReal_pow,Complex.ofReal_natCast]

lemma scaleK_ne (k : ℕ) {n : ℕ} (hn : 0 < n) : scaleK k n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'

def normalizedQ (k : ℕ) : Forms 1 k →ₗ[ℂ] (ℕ → ℂ) where
  toFun F n := qCoefficient F n / scaleK k n
  map_add' F G := by funext n;rw [qCoefficient_add,add_div];rfl
  map_smul' z F := by funext n;rw [qCoefficient_smul,mul_div_assoc];rfl

lemma q_zero {k : ℕ} (F : Forms 1 k) : qCoefficient F 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero F zero_lt_one (one_mem_strictPeriods 1)

lemma normalizedQ_apply {k : ℕ} (F : Forms 1 k) (n : ℕ) :
    normalizedQ k F n = qCoefficient F n / scaleK k n := rfl

def holLine (k m n : ℕ) := if n = 0 then 0 else holGram k n m

lemma holLine_expansion {w m n : ℕ} (hw : 1 ≤ w) (hm : 0 < m) (hn : 0 < n) :
    holGram (2*w) n m = (scaleK (2*w) m / scaleK (2*w) n) *
      qCoefficient (evenWeightCuspForm (N:=1) hw hm) n := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [qCoefficient_evenWeightCuspForm hw hm hn,holGram,wholePair,← modulus_inj.tsum_eq
    (by intro q hq;by_contra h;exact hq (by rw [modulus_range h,ordSlot_zero]))]
  simp_rw [modulus_term]
  rw [mul_add,←tsum_mul_left]
  refine congrArg₂ (·+·) ?_ ?_
  · split_ifs with t
    · subst m
      rw [div_self (scaleK_ne _ hn),one_mul]
    · rw [mul_zero]
  · apply tsum_congr
    intro q
    have e := traceKernel_normalization (2*w) hn' hm' q.val
    rw [Real.div_rpow hm'.le hn'.le,Complex.ofReal_div] at e
    rw [← e]
    unfold scaleK
    ring

lemma holLine_range {w m : ℕ} (hw : 1 ≤ w) (hm : 0 < m) :
    holLine (2*w) m ∈ (normalizedQ (2*w)).range := by
  refine ⟨scaleK (2*w) m • evenWeightCuspForm (N:=1) hw hm,?_⟩
  funext n
  rw [normalizedQ_apply,qCoefficient_smul,holLine]
  rcases Nat.eq_zero_or_pos n with e|e
  · simp [e,q_zero]
  rw [ite_eq_right e.ne',holLine_expansion hw hm e]
  ring

end UniformDivisor.Spectral
end
end

/-! ## Hol Shift -/

section
/-! The Fourier-side prime operator on the span of prime-power Poincaré series. -/
noncomputable section
namespace UniformDivisor.Spectral

lemma split_prime_gcd {p n : ℕ} (hp : p.Prime) (r : ℕ) (F : ℕ → ℂ) :
    ∑ d ∈ ((p*n).gcd (p^(r+1))).divisors, F d =
      F 1 + ∑ d ∈ (n.gcd (p^r)).divisors, F (p*d) := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right n (p^r))
  rw [pow_succ',Nat.gcd_mul_left,hk,←pow_succ']
  simpa using prime_divisor_split hp one_pos hp.not_dvd_one k F

lemma selberg_scaled {K : ℕ → ℕ → ℂ} (h : SelbergRule K) {p n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (r : ℕ) :
    K (p*n) (p^(r+1)) = K 1 (n*p^(r+2)) + K n (p^r) := by
  have pp := hp.pos
  rw [h _ _ (Nat.mul_pos pp hn) (by positivity),split_prime_gcd hp,h n _ hn (by positivity)]
  simp only [Nat.div_one,show p*n*p^(r+1) = n*p^(r+2) by ring]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [pow_succ',Nat.mul_div_mul_left _ _ pp,Nat.mul_div_mul_left _ _ pp]

lemma selberg_succ {K : ℕ → ℕ → ℂ} (h : SelbergRule K) {p n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (r : ℕ) :
    K n (p^(r+1)) = K 1 (n*p^(r+1)) + if p ∣ n then K (n/p) (p^r) else 0 := by
  split_ifs with d
  · obtain ⟨m,rfl⟩ := d
    rw [Nat.mul_div_cancel_left _ hp.pos,selberg_scaled h hp (Nat.pos_of_mul_pos_left hn) r,
      show p*m*p^(r+1) = m*p^(r+2) by ring]
  have co := (hp.coprime_iff_not_dvd.mpr d).symm.pow_right (r+1)
  rw [h _ _ hn (pow_pos hp.pos _),co.gcd_eq_one]
  simp

lemma selberg_one {K : ℕ → ℕ → ℂ} (h : SelbergRule K) {n : ℕ} (hn : 0 < n) :
    K n 1 = K 1 n := by
  rw [h _ _ hn one_pos]
  simp

def heckeShift (p : ℕ) : Module.End ℂ (ℕ → ℂ) where
  toFun v n := v (p*n) + if p ∣ n then v (n/p) else 0
  map_add' v w := by funext n;simp only [Pi.add_apply];split <;> ring
  map_smul' a v := by funext n;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];split <;> ring

lemma heckeShift_apply (p : ℕ) (v : ℕ → ℂ) (n : ℕ) :
    heckeShift p v n = v (p*n) + if p ∣ n then v (n/p) else 0 := rfl

lemma heckeShift_first {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    heckeShift p (holLine k 1) = holLine k p := by
  funext n
  rw [heckeShift_apply]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [holLine]
  have h := holGram_selberg hk
  have e := selberg_succ h hp hn 0
  simp only [Nat.zero_add,pow_zero,pow_one,mul_comm n p] at e
  simp only [holLine,ite_eq_right hn.ne',ite_eq_right (Nat.mul_pos hp.pos hn).ne',
    selberg_one h (Nat.mul_pos hp.pos hn),e]
  by_cases d : p ∣ n
  · simp [d,(pos_quotient hn d).ne']
  · simp [d]

lemma heckeShift_succ {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (r : ℕ) :
    heckeShift p (holLine k (p^(r+1))) = holLine k (p^(r+2)) + holLine k (p^r) := by
  funext n
  rw [heckeShift_apply,Pi.add_apply]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [holLine]
  have h := holGram_selberg hk
  simp only [holLine,ite_eq_right hn.ne',ite_eq_right (Nat.mul_pos hp.pos hn).ne']
  rw [selberg_scaled h hp hn,selberg_succ h hp hn (r+1)]
  by_cases d : p ∣ n
  · rw [ite_eq_left d,ite_eq_left d,ite_eq_right (pos_quotient hn d).ne'];ring
  · simp [d]

def holSpace (k p : ℕ) : Submodule ℂ (ℕ → ℂ) :=
  Submodule.span ℂ (Set.range (fun r : ℕ => holLine k (p^r)))

lemma holSpace_mem (k p r : ℕ) : holLine k (p^r) ∈ holSpace k p :=
  Submodule.subset_span (Set.mem_range_self (f:=fun r : ℕ => holLine k (p^r)) r)

lemma holSpace_range {w p : ℕ} (hw : 1 ≤ w) (hp : p.Prime) :
    holSpace (2*w) p ≤ (normalizedQ (2*w)).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact holLine_range hw (pow_pos hp.pos r)

lemma holSpace_finite {w p : ℕ} (hw : 1 ≤ w) (hp : p.Prime) :
    FiniteDimensional ℂ (holSpace (2*w) p) := by
  let : FiniteDimensional ℂ (Erdos287.HolomorphicSieve.Forms 1 (2*w)) := level_one_finite _
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective (holSpace_range hw hp))

lemma holSpace_stable {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    holSpace k p ≤ (holSpace k p).comap (heckeShift p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap]
  cases r with
  | zero => simpa [heckeShift_first hk hp] using holSpace_mem k p 1
  | succ r =>
    rw [heckeShift_succ hk hp]
    exact (holSpace k p).add_mem (holSpace_mem k p (r+2)) (holSpace_mem k p r)

end UniformDivisor.Spectral
end
end

/-! ## Geometric Growth -/

section
/-! Growth of a linear recurrence on a finite-dimensional space.
We use generalized eigenspaces so no choice of inner product is needed. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Module.End

def geom (q : ℝ) : Submodule ℂ (ℕ → ℂ) :=
  { carrier := {a | ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ ≤ C*q^n}
    zero_mem' := ⟨0,le_rfl,fun n => by simp⟩, add_mem' := by
      rintro a b ⟨A,hA,x⟩ ⟨B,hB,y⟩
      refine ⟨A+B,add_nonneg hA hB,fun n => ?_⟩
      rw [Pi.add_apply,add_mul]
      exact (norm_add_le ..).trans (add_le_add (x n) (y n))
    smul_mem' := by
      rintro z a ⟨A,hA,x⟩
      refine ⟨‖z‖*A,by positivity,fun n => ?_⟩
      rw [Pi.smul_apply,norm_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (x n) (norm_nonneg _) }

theorem geom_step {q : ℝ} {a b : ℕ → ℂ} {z : ℂ} (hz : ‖z‖ < q)
    (hb : b ∈ geom q) (eq : ∀ n, a (n+1) = z*a n+b n) : a ∈ geom q := by
  obtain ⟨C,hC,c⟩ := hb
  have hq := (norm_nonneg z).trans_lt hz
  have u := sub_pos.mpr hz
  let D := ‖a 0‖ + C/(q-‖z‖)
  have hd : 0 ≤ D := by unfold D;positivity
  have t : ‖z‖*D+C ≤ q*D := by
    have s : C ≤ D*(q-‖z‖) :=
      (div_le_iff₀ u).mp (le_add_of_nonneg_left (norm_nonneg _))
    linarith
  refine ⟨D,hd,?_⟩
  intro n
  induction n with
  | zero => rw [pow_zero,mul_one];exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    rw [eq]
    apply (norm_add_le ..).trans
    rw [norm_mul,pow_succ]
    apply (add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg _)) (c n)).trans
    nlinarith only [mul_le_mul_of_nonneg_right t (pow_nonneg hq.le n)]

lemma geom_shift {q : ℝ} {a : ℕ → ℂ} (hq : 0 ≤ q) (h : a ∈ geom q) :
    (fun n => a (n+1)) ∈ geom q := by
  obtain ⟨C,hC,c⟩ := h
  exact ⟨C*q,mul_nonneg hC hq,fun n => (c (n+1)).trans_eq (by rw [pow_succ',mul_assoc])⟩

lemma geom_second {q : ℝ} {a b : ℕ → ℂ} {x y : ℂ} (hx : ‖x‖ < q) (hy : ‖y‖ < q)
    (hxy : x*y=1) (hb : b ∈ geom q)
    (eq : ∀ n, a (n+2) + a n - (x+y)*a (n+1) = b (n+1)) : a ∈ geom q := by
  let c := fun n => a (n+1) - y*a n
  have hc : c ∈ geom q := by
    apply geom_step hx (geom_shift ((norm_nonneg _).trans hx.le) hb)
    intro n
    dsimp only [c]
    rw [← eq]
    linear_combination (a n)*hxy
  exact geom_step hy hc (fun n => by dsimp only [c];ring)

theorem submodule_full_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (S : Submodule ℂ V)
    (h : ∀ μ : ℂ, T.HasEigenvalue μ → ∀ u : V, T u - μ • u ∈ S → u ∈ S) :
    ∀ u, u ∈ S := by
  suffices ⊤ ≤ S from fun u => this Submodule.mem_top
  rw [← iSup_maxGenEigenspace_eq_top T]
  apply iSup_le
  intro μ
  by_cases e : T.maxGenEigenspace μ = ⊥
  · rw [e];exact bot_le
  rw [maxGenEigenspace_eq_genEigenspace_finrank] at e
  have he := hasEigenvalue_of_hasGenEigenvalue (f:=T) (μ:=μ) (k:=Module.finrank ℂ V) e
  intro u hu
  obtain ⟨k,hk⟩ := (mem_maxGenEigenspace T μ u).mp hu
  induction k generalizing u with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hk
    exact hk ▸ S.zero_mem
  | succ k ih =>
    rw [pow_succ,mul_apply_eq_comp] at hk
    exact h μ he u (ih (u:=T u - μ • u) ((mem_maxGenEigenspace T μ _).mpr ⟨k,hk⟩) hk)

end UniformDivisor.Spectral
end
end

/-! ## Hol Roots -/

section
/-! Bounds on the normalized local roots imply prime-power bounds for the full
Petersson trace, without any uniformity in the weight. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Filter BlueMod.FI

def RootBound (μ : ℂ) (q : ℝ) : Prop :=
  ∃ x y : ℂ, x+y=μ ∧ x*y=1 ∧ ‖x‖ ≤ q ∧ ‖y‖ ≤ q

def HolRoots (k p : ℕ) (q : ℝ) : Prop :=
  ∀ (v : ℕ → ℂ) (μ : ℂ), v ∈ holSpace k p → v ≠ 0 → heckeShift p v = μ • v →
    RootBound μ q

def evaluatePowers (p : ℕ) : Module.End ℂ (ℕ → ℂ) where
  toFun v r := v (p^r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem growth_powers {p w : ℕ} (hp : p.Prime) (hw : 1 ≤ w)
    {s q : ℝ} (h : HolRoots (2*w) p s) (hs : s < q) {v : ℕ → ℂ}
    (hv : v ∈ holSpace (2*w) p) : (fun r : ℕ => v (p^r)) ∈ geom q := by
  let S := holSpace (2*w) p
  let : FiniteDimensional ℂ S := holSpace_finite hw hp
  have mem (v : ℕ → ℂ) (h : v ∈ S) : heckeShift p v ∈ S :=
    holSpace_stable (k:=2*w) (by omega) hp h
  let T : Module.End ℂ S := (heckeShift p).restrict mem
  let F : S →ₗ[ℂ] (ℕ → ℂ) := (evaluatePowers p).comp S.subtype
  suffices ∀ v : S, v ∈ (geom q).comap F from this ⟨v,hv⟩
  apply submodule_full_of_eigen T
  intro μ hμ u hu
  obtain ⟨t,ht,ht'⟩ := hμ.exists_hasEigenvector
  have he : heckeShift p t.val = μ • t.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp ht)
  obtain ⟨x,y,e,b,hx,hy⟩ := h t.val μ t.property (fun g => ht' (Subtype.ext g)) he
  change (fun r : ℕ => u.val (p^r)) ∈ geom q
  change (fun r : ℕ => heckeShift p u.val (p^r) - μ * u.val (p^r)) ∈ geom q at hu
  apply geom_second (hx.trans_lt hs) (hy.trans_lt hs) b hu
  intro n
  have a : p ∣ p^(n+1) := dvd_pow_self _ (by omega)
  rw [e,heckeShift_apply,ite_eq_left a,show p^(n+1)/p=p^n by
    rw [pow_succ,Nat.mul_div_cancel _ hp.pos],←pow_succ']

lemma hol_trace_powers {p w : ℕ} (hp : p.Prime) (hw : 1 ≤ w)
    {s q : ℝ} (h : HolRoots (2*w) p s) (hs : s < q) (hq : 1 < q) :
    (fun r : ℕ => holGram (2*w) (p^r) (p^r)) ∈ geom (q^2) := by
  have hv : holLine (2*w) 1 ∈ holSpace (2*w) p := by simpa using holSpace_mem (2*w) p 0
  obtain ⟨C,hC,c⟩ := growth_powers hp hw h hs hv
  have pp := hp.pos
  let F := fun r : ℕ => holGram (2*w) 1 (p^(2*r))
  have hg : F ∈ geom (q^2) := by
    refine ⟨C,hC,fun n => ?_⟩
    have u := c (2*n)
    simpa only [F,holLine,ite_eq_right (pow_pos pp _).ne',
      selberg_one (holGram_selberg (k:=2*w) (by omega)) (pow_pos pp _),pow_mul q] using u
  have hh := geom_shift (sq_nonneg q) hg
  apply geom_step (z:=1) (by rw [norm_one];exact one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0)) hh
  intro r
  dsimp only [F]
  rw [one_mul,show 2*(r+1)=r+1+(r+1) by omega,pow_add p (r+1) (r+1)]
  have e := selberg_scaled (holGram_selberg (k:=2*w) (by omega)) hp (pow_pos pp r) r
  rw [← pow_succ',show p^r*p^(r+2)=p^(r+1)*p^(r+1) by ring] at e
  rw [e,add_comm]

def HolHecke (θ : ℝ) : Prop :=
  ∀ w p : ℕ, 1 ≤ w → p.Prime → HolRoots (2*w) p ((p:ℝ)^θ)

lemma hol_energies (H : HolHecke (0)) {p : ℕ} (hp : p.Prime)
    {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, holUnit k (p^r) ≤ C * (((p:ℝ)^(0+δ))^r)^2 := by
  by_cases he : 2 ≤ k ∧ Even k
  · obtain ⟨t,⟨w,rfl⟩⟩ := he
    rw [←two_mul]
    have hw : 1 ≤ w := by omega
    have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    obtain ⟨C,hC,c⟩ := hol_trace_powers hp hw (H w p hw hp)
      (Real.rpow_lt_rpow_of_exponent_lt pp (lt_add_of_pos_right _ hd))
      (Real.one_lt_rpow pp (by positivity))
    refine ⟨(2*w-1:ℕ)*C,by positivity,fun r => ?_⟩
    rw [holUnit_eq hw _ (pow_pos hp.pos _),mul_assoc,←pow_mul,mul_comm r,pow_mul]
    exact mul_le_mul_of_nonneg_left (c r) (Nat.cast_nonneg _)
  · refine ⟨0,le_rfl,fun r => ?_⟩
    change repoHol 1 {((p^r:ℕ):ℤ)} BlueMod.FI.one k ≤ _
    simp [repoHol,he]

theorem local_hol (H : HolHecke (0)) : LocalHol := by
  intro K δ hd p hp
  choose C hC c using hol_energies H hp hd
  let D := ∑ k ∈ Finset.range K, wdec 1 k * C k
  have w (k : ℕ) := wdec_nonneg zero_le_one k (Nat.cast_nonneg k)
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => mul_nonneg (w k) (hC k)
  refine ⟨√D,frequently_atTop.mpr ?_⟩
  intro r
  refine ⟨r,le_rfl,?_⟩
  change √(∑ k ∈ Finset.range K, wdec 1 k * holUnit k (p^r)) ≤ _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hD]
  unfold D
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (c k r) (w k)

end UniformDivisor.Spectral

end
end

/-! ## Weak Roots -/

section
/-! A root bound from growth of the Fourier coefficients.
Only one nonvanishing prime-to-p coefficient is needed. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Filter

lemma nonzero_base {p : ℕ} (hp : p.Prime) {v : ℕ → ℂ} {μ : ℂ}
    (hz : v 0 = 0) (hne : v ≠ 0) (he : heckeShift p v = μ • v) :
    ∃ n, 0 < n ∧ ¬p ∣ n ∧ v n ≠ 0 := by
  classical
  have h : ∃ n, v n ≠ 0 := Function.ne_iff.mp hne
  let n := Nat.find h
  have a : v n ≠ 0 := Nat.find_spec h
  have b : 0 < n := Nat.pos_of_ne_zero fun t => a (t ▸ hz)
  refine ⟨n,b,?_,a⟩
  intro d
  have e := congrFun he (n/p)
  simp only [heckeShift_apply,Pi.smul_apply,smul_eq_mul,Nat.mul_div_cancel' d] at e
  have g : n/p < n := Nat.div_lt_self b hp.one_lt
  have f (m : ℕ) (l : m < n) : v m = 0 := by
    by_contra t
    exact l.not_ge (Nat.find_min' h t)
  apply a
  simpa [f _ g,f _ ((Nat.div_le_self _ p).trans_lt g)] using e

lemma plain_recurrence {p : ℕ} (hp : p.Prime) {v : ℕ → ℂ} {μ x y : ℂ}
    (he : heckeShift p v = μ • v) (hs : x+y = μ) (hm : x*y = 1)
    {n : ℕ} (hd : ¬p ∣ n) (r : ℕ) :
    v (p^(r+1)*n) - y*v (p^r*n) = x^(r+1) * v n := by
  subst μ
  induction r with
  | zero =>
    have e := congrFun he n
    simp only [heckeShift_apply,Pi.smul_apply,smul_eq_mul,ite_eq_right hd,add_zero] at e
    rw [pow_zero,pow_one,pow_one,one_mul,e]
    ring
  | succ r ih =>
    have e := congrFun he (p^(r+1)*n)
    have a : p^(r+1)*n=p*(p^r*n) := by ring
    have b : p ∣ p^(r+1)*n := by rw [a];exact dvd_mul_right ..
    simp only [heckeShift_apply,Pi.smul_apply,smul_eq_mul,ite_eq_left b,
      show p^(r+1)*n/p = p^r*n by rw [a,Nat.mul_div_cancel_left _ hp.pos],
      show p*(p^(r+1)*n)=p^(r+1+1)*n by ring] at e
    rw [pow_succ' x (r+1),mul_assoc x,← ih]
    linear_combination e + (v (p^r*n))*hm

theorem root_le_of_geom {p : ℕ} (hp : p.Prime) {v : ℕ → ℂ} {μ x y : ℂ} {q : ℝ}
    (hq : 0 < q) (hz : v 0 = 0) (hne : v ≠ 0) (he : heckeShift p v = μ • v)
    (hs : x+y = μ) (hm : x*y = 1)
    (growth : ∀ n, 0 < n → (fun r : ℕ => v (p^r*n)) ∈ geom q) : ‖x‖ ≤ q := by
  obtain ⟨n,hn,d,t⟩ := nonzero_base hp hz hne he
  obtain ⟨C,hC,c⟩ := growth n hn
  by_contra! h
  have hx := hq.trans h
  have hn' := norm_pos_iff.mpr t
  let M := C*q + ‖y‖*C
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (M/(‖x‖*‖v n‖)) ((one_lt_div hq).mpr h)
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at hr
  apply hr.not_ge
  have e := norm_sub_le (v (p^(r+1)*n)) (y*v (p^r*n))
  rw [plain_recurrence hp he hs hm d,norm_mul,norm_mul,norm_pow] at e
  have b := e.trans (add_le_add (c (r+1)) (mul_le_mul_of_nonneg_left (c r) (norm_nonneg y)))
  rw [pow_succ,pow_succ] at b
  unfold M
  linarith

lemma root_pair (μ : ℂ) : ∃ x y : ℂ, x+y = μ ∧ x*y = 1 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (μ^2-4) (by decide : 0 < 2)
  refine ⟨(μ+z)/2,(μ-z)/2,by ring,?_⟩
  linear_combination -hz/4

lemma RootBound.of_geom {p : ℕ} (hp : p.Prime) {v : ℕ → ℂ} {μ : ℂ} {q : ℝ}
    (hq : 0 < q) (hz : v 0 = 0) (hne : v ≠ 0) (he : heckeShift p v = μ • v)
    (growth : ∀ n, 0 < n → (fun r : ℕ => v (p^r*n)) ∈ geom q) : RootBound μ q := by
  obtain ⟨x,y,s,m⟩ := root_pair μ
  refine ⟨x,y,s,m,root_le_of_geom hp hq hz hne he s m growth,?_⟩
  exact root_le_of_geom hp hq hz hne he ((add_comm ..).trans s) ((mul_comm ..).trans m) growth

end UniformDivisor.Spectral
end
end

/-! ## Seen Eigen -/

section
/-! Extracting a joint eigenvector which contributes to a specified
spectral coefficient from an outlying Hecke eigenvalue. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real MeasureTheory Set Erdos287 Erdos287.MaassPoincare Erdos287.SpectralResolution
open Erdos287.SpectralGap Erdos287.SpectralGap.Hecke Erdos287.KuznetsovRadial
open Module.End
open Erdos287.TauCetiPort.Smooth

theorem joint_seen {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (v : E) (hv : v ∈ V)
    (w : E) (hw : inner ℂ w v ≠ 0)
    (A : ι → E →L[ℂ] E) (hs : ∀ i, IsSelfAdjoint (A i))
    (hc : ∀ i j, Commute (A i) (A j)) (h : ∀ i (u : V), A i u.val ∈ V) :
    ∃ (u : E) (χ : ι → ℂ), inner ℂ w u ≠ 0 ∧ u ∈ V ∧ ∀ i, A i u = χ i • u := by
  let T (i : ι) := (((A i).domRestrict V).codRestrict V (h i)).toLinearMap
  have ht (i) : (T i).IsSymmetric := fun v t => (hs i).isSymmetric v.val t.val
  have ct : Pairwise fun i j => Commute (T i) (T j) := by
    intro i j _
    apply LinearMap.ext
    intro u
    exact Subtype.ext (congrArg (fun B : E →L[ℂ] E => B u.val) (hc i j).eq)
  have e := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht ct
  let S (χ : ι → ℂ) := ⨅ i, eigenspace (T i) (χ i)
  let f : V →ₗ[ℂ] ℂ := (innerₛₗ ℂ w).comp V.subtype
  by_contra! hn
  have hle : (⨆ χ, S χ) ≤ LinearMap.ker f := by
    apply iSup_le
    intro χ u hu
    change inner ℂ w u.val = 0
    by_contra a
    obtain ⟨i,b⟩ := hn u.val χ a u.property
    have t : u ∈ eigenspace (T i) (χ i) := (iInf_le (fun j => eigenspace (T j) (χ j)) i) hu
    exact b (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp t))
  have hvv : (⟨v,hv⟩ : V) ∈ ⨆ χ, S χ := by rw [show (⨆ χ, S χ) = ⊤ from e];trivial
  exact hw (hle hvv)

lemma heavy_seen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (h : IsSelfAdjoint A) (a : ℝ) (w : H)
    (hw : heavy h a w ≠ 0) : inner ℂ w (heavy h a w) ≠ 0 := by
  have s : IsSelfAdjoint (heavy h a) :=
    (realProjection_isStarProjection A h _ (meas_exterior a)).isSelfAdjoint
  have e := s.isSymmetric w (heavy h a w)
  change inner ℂ (heavy h a w) (heavy h a w) = inner ℂ w (heavy h a (heavy h a w)) at e
  rw [heavy_fixed] at e
  rw [← e]
  exact fun t => hw (inner_self_eq_zero.mp t)

theorem extract_joint {p : ℕ} (hp : p.Prime) (T : ℝ) {a : ℝ} (ha : 2 < a)
    {w : Surface} (hf : band T w = w) (hz : atomZero w = 0)
    (hw : a*‖w‖ < ‖primeOp hp w‖) :
    ∃ u χ, Joint u χ ∧ band T u = u ∧ inner ℂ w u ≠ 0 ∧ a ≤ ‖χ (some ⟨p,hp⟩)‖ := by
  let : FiniteDimensional ℂ (isolated hp T a) := finite_isolated hp T ha
  have t := isolated_projection hp T a hf hz
  have x := heavy_seen (primeOp_self hp) a w (fun h =>
    hw.not_ge (heavy_upper (primeOp_self hp) a w h (by linarith)))
  obtain ⟨u,χ,v,mem,he⟩ := joint_seen (isolated hp T a) _ t w x jointOp joint_self
    joint_commute (fun i z => isolated_invariant hp (joint_commute none i)
      (joint_commute (some ⟨p,hp⟩) i) T a z)
  obtain ⟨⟨b,hz⟩,hu⟩ := (mem_isolated hp T a u).mp mem
  have ne : u ≠ 0 := fun h => v (by rw [h,inner_zero_right])
  refine ⟨u,χ,⟨ne,hz,he⟩,b,v,?_⟩
  have l := heavy_lower (primeOp_self hp) a u hu
  have e : primeOp hp u = χ (some ⟨p,hp⟩) • u := he (some ⟨p,hp⟩)
  rw [e,norm_smul] at l
  exact le_of_mul_le_mul_right (le_of_sq_le_sq l (by positivity)) (norm_pos_iff.mpr ne)

set_option maxHeartbeats 750000 in
lemma weighted_subspace (T : ℝ) (n : ℕ) :
    band T (weighted T zero_le_one n) = weighted T zero_le_one n ∧
    atomZero (weighted T zero_le_one n) = 0 := by
  let G := surfaceBorelCalculus (N:=1) one_pos (rootRho zero_le_one)
  have c : Commute (surfaceResolvent (N:=1) one_pos) G := by
    apply Commute.symm
    apply ContinuousLinearMap.ext
    intro u
    exact surfaceBorelCalculus_commuting (N:=1) one_pos (surfaceResolvent one_pos)
      (Commute.refl _) (rootRho zero_le_one) u
  by_cases h : (n:ℤ) = 0
  · simp [weighted,coeff,h]
  rw [weighted,coeff,dite_eq_left h]
  change band T (G _) = G _ ∧ atomZero (G _) = 0
  rw [band_commute c,atomZero_commute c]
  have x : band T (bandRadialCoefficient (N:=1) one_pos T n h) =
      bandRadialCoefficient (N:=1) one_pos T n h :=
    bandRadialCoefficient_projection one_pos T n h
  have z : atomZero (bandRadialCoefficient (N:=1) one_pos T n h) = 0 :=
    zero_projection_bandRadialCoefficient one_pos T n h
  rw [x,z,map_zero]
  exact ⟨rfl,rfl⟩

end UniformDivisor.Spectral
end
end

/-! ## Hecke Series -/

section
/-! The scalar coefficient sequence of a simultaneous eigenvector.
Its value at one determines all positive coefficients. -/
noncomputable section
namespace UniformDivisor.Spectral

def seen (T : ℝ) (u : Surface) (n : ℕ) : ℂ := inner ℂ (weighted T zero_le_one n) u

lemma seen_zero (T : ℝ) (u : Surface) : seen T u 0 = 0 := by simp [seen,weighted,coeff]

lemma Joint.shift {u : Surface} {χ : Operators → ℂ} (h : Joint u χ) (T : ℝ)
    (p : Nat.Primes) : heckeShift p.val (seen T u) = χ (some p) • seen T u := by
  funext n
  rw [heckeShift_apply,Pi.smul_apply,smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [seen_zero]
  have e := (primeOp_self p.property).isSymmetric (weighted T zero_le_one n) u
  change inner ℂ (primeOp p.property (weighted T zero_le_one n)) u =
    inner ℂ (weighted T zero_le_one n) (jointOp (some p) u) at e
  rw [h.eigen,inner_smul_right,prime_weighted p.property hn,inner_add_left] at e
  unfold seen
  split <;> simp_all only [ite_true,ite_false,inner_zero_left,add_comm]

lemma Joint.recurrence {u : Surface} {χ : Operators → ℂ} (h : Joint u χ)
    (T : ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    seen T u (p*n) = χ (some ⟨p,hp⟩) * seen T u n -
      if p ∣ n then seen T u (n/p) else 0 := by
  rw [eq_sub_iff_add_eq]
  exact congrFun (h.shift T ⟨p,hp⟩) n

lemma Joint.first {u : Surface} {χ : Operators → ℂ} (h : Joint u χ)
    (T : ℝ) (a : seen T u 1 = 0) : seen T u = 0 := by
  funext n
  change seen T u n = 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact seen_zero T u
    by_cases e : n = 1
    · exact e ▸ a
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    have t : n / p < n := Nat.div_lt_self hn hp.one_lt
    have f : seen T u n = seen T u (p*(n/p)) := by rw [Nat.mul_div_cancel' d]
    rw [f,h.recurrence T hp,ih _ t,ih _ ((Nat.div_le_self _ p).trans_lt t)]
    simp

lemma Joint.normalize {u : Surface} {χ : Operators → ℂ} (h : Joint u χ)
    (T : ℝ) (hf : band T u = u) (a : seen T u 1 ≠ 0) :
    ∃ v, Joint v χ ∧ band T v = v ∧ seen T v 1 = 1 := by
  let z := (seen T u 1)⁻¹
  refine ⟨z • u,⟨smul_ne_zero (inv_ne_zero a) h.nonzero,?_,?_⟩,?_,?_⟩
  · rw [map_smul,h.orthogonal,smul_zero]
  · intro i
    rw [map_smul,h.eigen,smul_comm]
  · rw [map_smul,hf]
  · rw [seen,inner_smul_right]
    exact inv_mul_cancel₀ a

structure Normalized (T : ℝ) (u : Surface) (χ : Operators → ℂ) : Prop extends Joint u χ where
  projected : band T u = u
  first_value : seen T u 1 = 1

lemma Normalized.prime {T : ℝ} {u : Surface} {χ : Operators → ℂ} (h : Normalized T u χ)
    (p : Nat.Primes) : seen T u p.val = χ (some p) := by
  obtain ⟨p,hp⟩ := p
  simpa [hp.not_dvd_one,h.first_value] using h.toJoint.recurrence T hp 1

lemma Normalized.mul {T : ℝ} {u : Surface} {χ : Operators → ℂ} (h : Normalized T u χ)
    (m n : ℕ) (co : m.Coprime n) : seen T u (m*n) = seen T u m * seen T u n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [seen_zero]
    by_cases e : m = 1
    · simp [e,h.first_value]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    have t : m / p < m := Nat.div_lt_self hm hp.one_lt
    have c := co.of_dvd_left (Nat.div_dvd_of_dvd d)
    have nd := hp.coprime_iff_not_dvd.mp (co.of_dvd_left d)
    have y : seen T u m = seen T u (p*(m/p)) := by rw [Nat.mul_div_cancel' d]
    have x : m*n = p*((m/p)*n) := by rw [← mul_assoc,Nat.mul_div_cancel' d]
    rw [x,y,h.recurrence T hp,h.recurrence T hp,ih _ t c]
    simp only [hp.dvd_mul,nd,or_false]
    by_cases b : p ∣ m/p
    · rw [ite_eq_left b,ite_eq_left b,Nat.mul_div_right_comm b,
        ih _ ((Nat.div_le_self _ p).trans_lt t) (c.of_dvd_left (Nat.div_dvd_of_dvd b))]
      ring
    · simp [b,mul_assoc]

end UniformDivisor.Spectral
end
end

/-! ## Normalized Radius -/

section
/-! Sharp equivalence between a bound on individual normalized Hecke roots
and the needed uniform estimates at arbitrary spectral cutoffs. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Filter BlueMod.FI

def SequenceBound (θ : ℝ) (v : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖v n‖ ≤ C * (n:ℝ)^(θ+ε/2)

theorem root_le_of_bound {θ : ℝ} {p : ℕ} (hp : p.Prime) {v : ℕ → ℂ} {μ x y : ℂ}
    (hz : v 0 = 0) (hne : v ≠ 0) (he : heckeShift p v = μ • v)
    (hs : x+y = μ) (hm : x*y = 1) (h : SequenceBound θ v) : ‖x‖ ≤ (p:ℝ)^θ := by
  have hpos : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ct : ContinuousAt (fun ε : ℝ => (p:ℝ)^(θ+ε/2)) 0 := by fun_prop
  have t (ε : ℝ) (he₀ : 0 < ε) (he₁ : ε ≤ 1/2) : ‖x‖ ≤ (p:ℝ)^(θ+ε/2) := by
    obtain ⟨C,hC,c⟩ := h ε he₀ he₁
    apply root_le_of_geom hp (by positivity) hz hne he hs hm
    intro n hn
    refine ⟨C*(n:ℝ)^(θ+ε/2),by positivity,fun r => (c _ (Nat.mul_pos (pow_pos hp.pos r) hn)).trans_eq ?_⟩
    rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity),mul_comm (r:ℝ),Real.rpow_mul_natCast (by positivity)]
    ring
  simpa using ge_of_tendsto (ct.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))) (b:=‖x‖)
    (by
      filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ε h₀ h₁
      exact t ε h₀ (le_of_lt h₁))

lemma RootBound.of_sequence {θ : ℝ} {p : ℕ} (hp : p.Prime) {v : ℕ → ℂ} {μ : ℂ}
    (hz : v 0 = 0) (hne : v ≠ 0) (he : heckeShift p v = μ • v)
    (h : SequenceBound θ v) : RootBound μ ((p:ℝ)^θ) := by
  obtain ⟨x,y,s,m⟩ := root_pair μ
  refine ⟨x,y,s,m,root_le_of_bound hp hz hne he s m h,?_⟩
  exact root_le_of_bound hp hz hne he ((add_comm ..).trans s) ((mul_comm ..).trans m) h

lemma RootBound.radius {μ : ℂ} {q : ℝ} (h : RootBound μ q) (hq : 0 < q) :
    ‖μ‖ ≤ q + q⁻¹ := by
  obtain ⟨x,y,rfl,m,hx,hy⟩ := h
  have a : ‖x‖*‖y‖ = 1 := by rw [←norm_mul,m,norm_one]
  apply (norm_add_le x y).trans
  apply le_of_mul_le_mul_right _ hq
  rw [add_mul,add_mul,inv_mul_cancel₀ hq.ne']
  nlinarith only [a,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

def MaassRoots (θ : ℝ) : Prop :=
  ∀ {T u χ}, Normalized T u χ → ∀ p : Nat.Primes, RootBound (χ (some p)) ((p.val:ℝ)^θ)

def BandGrowth (θ : ℝ) : Prop :=
  ∀ (T ε : ℝ), 0 < ε → ε ≤ 1/2 → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    maassRow n T 1 ≤ C*(n:ℝ)^(2*θ+ε)

lemma BandGrowth.sequence {θ : ℝ} (H : BandGrowth θ) (T : ℝ) (u : Surface) :
    SequenceBound θ (seen T u) := by
  intro ε hε hε'
  obtain ⟨C,hC,c⟩ := H T ε hε hε'
  refine ⟨√C*‖u‖,by positivity,fun n hn => ?_⟩
  have a := c n hn
  rw [maassRow_norm (by omega) T zero_le_one] at a
  have b : ‖weighted T zero_le_one n‖ ≤ √C * (n:ℝ)^(θ+ε/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hC.le,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
      show (θ+ε/2)*2 = 2*θ+ε by ring]
    exact a
  apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
  exact (mul_le_mul_of_nonneg_right b (norm_nonneg u)).trans_eq (by ring)

lemma BandGrowth.roots {θ : ℝ} (H : BandGrowth θ) : MaassRoots θ := by
  intro T u χ h p
  have a : seen T u ≠ 0 := by
    intro e
    have b := h.first_value
    rw [e,Pi.zero_apply] at b
    exact zero_ne_one b
  exact RootBound.of_sequence p.property (seen_zero T u) a (h.toJoint.shift T p) (H.sequence T u)

theorem bandGrowth_quarter : BandGrowth (1/4) := by
  intro T ε hε hε'
  obtain ⟨C,hC,c⟩ := mside_maass hε hε'
  refine ⟨C*2,by positivity,fun n hn => ?_⟩
  have a : maassRow n T 1 ≤ C*(1+√(n:ℝ))*(n:ℝ)^ε := by
    simpa only [maassRow,Int.natAbs_natCast,Nat.gcd_one_left,Nat.cast_one,one_pow,
      one_mul,div_one,mul_one] using c 1 n T 1 one_pos (by omega) le_rfl
  have b := Real.one_le_sqrt.mpr (by exact_mod_cast hn : (1:ℝ) ≤ n)
  rw [Real.rpow_add (by positivity),show (2:ℝ)*(1/4)=1/2 by norm_num,← Real.sqrt_eq_rpow]
  apply a.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem roots_quarter : MaassRoots (1/4) := bandGrowth_quarter.roots

theorem bandGrowth_sharp (H : MaassPower) : BandGrowth (0) := by
  intro T ε hε hε'
  obtain ⟨C,hC,c⟩ := H ε hε hε'
  refine ⟨C,hC,fun n hn => ?_⟩
  rw [Real.rpow_add (by positivity),show (2:ℝ)*(0)=0 by norm_num,←mul_assoc]
  simpa only [Int.natAbs_natCast,one_pow,one_mul,mul_one] using c n T 1 (by omega) le_rfl

end UniformDivisor.Spectral
end
end

/-! ## Sharp Roots -/

section
/-! From the local roots to Maass spectral mass. -/
noncomputable section
namespace UniformDivisor.Spectral
open Real Filter

theorem weighted_radius {θ : ℝ} (H : MaassRoots θ) {p : ℕ} (hp : p.Prime)
    (T : ℝ) (m : ℕ) :
    ‖primeOp hp (weighted T zero_le_one m)‖ ≤
      ((p:ℝ)^θ+((p:ℝ)^θ)⁻¹)*‖weighted T zero_le_one m‖ := by
  let w := weighted T zero_le_one m
  by_cases h : w = 0
  · simp [show weighted T zero_le_one m = 0 from h]
  have pp := hp.pos
  have q : 0 < (p:ℝ)^θ := by positivity
  have e : 2 ≤ (p:ℝ)^θ+((p:ℝ)^θ)⁻¹ := by
    apply le_of_mul_le_mul_left _ q
    nlinarith only [mul_inv_cancel₀ q.ne',sq_nonneg ((p:ℝ)^θ-1)]
  have up := norm_pos_iff.mpr h
  rw [← div_le_iff₀ up]
  by_contra! g
  obtain ⟨a,ha,hg⟩ := exists_between g
  obtain ⟨hf,hz⟩ := weighted_subspace T m
  obtain ⟨u,χ,j,b,d,t⟩ := extract_joint hp T (e.trans_lt ha) hf hz ((lt_div_iff₀ up).mp hg)
  have first : seen T u 1 ≠ 0 := fun z => d (congrFun (j.first T z) m)
  obtain ⟨v,f,b',r⟩ := j.normalize T b first
  exact ha.not_ge (t.trans ((H (T:=T) (u:=v) (χ:=χ) ⟨f,b',r⟩ ⟨p,hp⟩).radius q))

theorem MaassRoots.local {θ : ℝ} (H : MaassRoots θ) (hθ : 0 < θ) (T : ℝ) :
    PrimeGrowth (fun n => √(maassRow n T 1)) θ := by
  intro p hp
  let v (k : ℕ) := weighted T zero_le_one (p^k:ℕ)
  have hz : primeOp hp (v 0) = v 1 := by
    simp only [v,pow_zero,pow_one,prime_weighted hp one_pos,ite_eq_right hp.not_dvd_one,zero_add,
      mul_one]
  have hs (k : ℕ) : primeOp hp (v (k+1)) = v k + v (k+2) := by
    have b : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
    unfold v
    rw [prime_weighted hp (pow_pos hp.pos _),ite_eq_left b,show p^(k+1)/p=p^k by
      rw [pow_succ,Nat.mul_div_cancel _ hp.pos],←pow_succ']
  have a := Real.one_lt_rpow (by exact_mod_cast hp.one_lt : (1:ℝ) < p) hθ
  obtain ⟨C,c⟩ := vector_growth (primeOp_self hp) hz hs a (fun k => weighted_radius H hp T _)
  refine ⟨C,frequently_atTop.mpr fun k => ⟨k,le_rfl,?_⟩⟩
  have pp := hp.pos
  change √(maassRow (p^k:ℕ) T 1) ≤ _
  rw [maassRow_norm (by positivity) T zero_le_one,Real.sqrt_sq (norm_nonneg _)]
  exact c k

theorem MaassRoots.mass (H : MaassRoots (0)) : MaassPower := by
  apply maass_power
  intro T δ hd
  apply MaassRoots.local _ (by positivity)
  intro U u χ t p
  obtain ⟨x,y,s,m,a,b⟩ := H t p
  have e := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.property.one_le : (1:ℝ) ≤ p.val) (show (0:ℝ) ≤ 0+δ by linarith)
  exact ⟨x,y,s,m,a.trans e,b.trans e⟩

end UniformDivisor.Spectral
end
end

/-! ## Joint Algebra -/

section
/-! Existence of common eigenvectors for commuting families on a finite
invariant subspace. No diagonalizability or cardinality restriction is used. -/
noncomputable section
namespace UniformDivisor.Spectral
open Module Module.End

section
variable {E ι : Type*} [AddCommGroup E] [Module ℂ E]

def stable (A : ι → Module.End ℂ E) (V : Submodule ℂ E) :=
  ∀ i, ∀ u ∈ V, A i u ∈ V

lemma stable.inter_eigen {A : ι → Module.End ℂ E} (hc : ∀ i j, Commute (A i) (A j))
    {V : Submodule ℂ E} (h : stable A V) (j : ι) (a : ℂ) :
    stable A (V ⊓ eigenspace (A j) a) := by
  intro i u hu
  refine ⟨h i u hu.1,mem_eigenspace_iff.mpr ?_⟩
  have e : A j (A i u) = A i (A j u) :=
    congrArg (fun T : Module.End ℂ E => T u) (hc j i).eq
  have d : A j u = a • u := mem_eigenspace_iff.mp hu.2
  rw [e,d,map_smul]

lemma common_character (A : ι → Module.End ℂ E) (hc : ∀ i j, Commute (A i) (A j))
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (h : stable A V) (hn : V ≠ ⊥) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ i, ∃ a : ℂ, A i v = a • v := by
  classical
  let P := fun n : ℕ => ∃ U : Submodule ℂ E, U ≤ V ∧ stable A U ∧ U ≠ ⊥ ∧ finrank ℂ U = n
  have f : ∃ n, P n := ⟨_,V,le_rfl,h,hn,rfl⟩
  obtain ⟨U,b,s,ne,e⟩ := Nat.find_spec f
  let : FiniteDimensional ℂ U := FiniteDimensional.of_injective _ (Submodule.inclusion_injective b)
  let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨v,hv,z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨v,b hv,z,fun i => ?_⟩
  let T : Module.End ℂ U := (A i).restrict (s i)
  obtain ⟨a,ha⟩ := T.exists_eigenvalue
  refine ⟨a,mem_eigenspace_iff.mp ?_⟩
  obtain ⟨w,hw,hw'⟩ := ha.exists_hasEigenvector
  let W := U ⊓ eigenspace (A i) a
  have hW : W ≠ ⊥ := by
    have mem : w.val ∈ W :=
      ⟨w.property,mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp hw))⟩
    intro t
    rw [t,Submodule.mem_bot] at mem
    exact hw' (Subtype.ext mem)
  have q : P (finrank ℂ W) := ⟨W,inf_le_left.trans b,s.inter_eigen hc i a,hW,rfl⟩
  have t : U ≤ W := by
    by_contra g
    have l : W < U := lt_of_le_not_ge inf_le_left g
    exact (Submodule.finrank_lt_finrank_of_lt l).not_ge (e.trans_le (Nat.find_min' f q))
  exact (t hv).2

end

lemma heckeShift_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Commute (heckeShift p) (heckeShift q) := by
  by_cases e : p=q
  · rw [e]
  have c := (Nat.coprime_primes hp hq).mpr e
  apply LinearMap.ext
  intro v
  funext n
  change heckeShift p (heckeShift q v) n = heckeShift q (heckeShift p v) n
  simp only [heckeShift_apply,c.dvd_mul_left,c.symm.dvd_mul_left,
    show p*(q*n) = q*(p*n) by ring]
  have t {r s : ℕ} (hr : r ∣ n) (co : s.Coprime r) :
      s ∣ n/r ↔ s ∣ n := by
    have a := co.dvd_mul_left (n:=n/r)
    rw [Nat.mul_div_cancel' hr] at a;exact a.symm
  by_cases d : p ∣ n
  · simp only [ite_eq_left d,Nat.mul_div_assoc _ d,t d c.symm]
    by_cases b : q ∣ n
    · simp only [ite_eq_left b,Nat.mul_div_assoc _ b,t b c,ite_eq_left d,
        Nat.div_div_eq_div_mul,mul_comm p q]
      ring
    · simp only [ite_eq_right b]
      ring
  · simp only [ite_eq_right d]
    by_cases b : q ∣ n
    · simp only [ite_eq_left b,Nat.mul_div_assoc _ b,t b c,ite_eq_right d]
      ring
    · simp only [ite_eq_right b]

end UniformDivisor.Spectral
end
end

/-! ## Hecke Data -/

section
/-! Abstract normalized Hecke eigenvalue sequences at level one. -/
noncomputable section
namespace UniformDivisor.Spectral

structure HeckeData (v : ℕ → ℂ) : Prop where
  zero : v 0 = 0
  one : v 1 = 1
  eigen : ∀ p : ℕ, p.Prime → heckeShift p v = v p • v

lemma HeckeData.ne {v : ℕ → ℂ} (h : HeckeData v) : v ≠ 0 :=
  fun e => one_ne_zero (h.one.symm.trans (congrFun e 1))

lemma HeckeData.step {v : ℕ → ℂ} (h : HeckeData v) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    v (p*n) = v p * v n - if p ∣ n then v (n/p) else 0 := by
  rw [eq_sub_iff_add_eq]
  exact congrFun (h.eigen _ hp) n

lemma HeckeData.unique {v : ℕ → ℂ} (h : HeckeData v) {w : ℕ → ℂ}
    (hz : w 0 = 0) (he : ∀ p : ℕ, p.Prime → heckeShift p w = v p • w) (n : ℕ) :
    w n = w 1 * v n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [h.zero,hz]
    by_cases e : n = 1
    · simp [e,h.one]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    have t : n/p < n := Nat.div_lt_self hn hp.one_lt
    have y : w (p*(n/p)) = v p * w (n/p) - if p ∣ n/p then w (n/p/p) else 0 :=
      eq_sub_iff_add_eq.mpr (congrFun (he _ hp) (n/p))
    have f : n = p*(n/p) := (Nat.mul_div_cancel' d).symm
    rw [f,y,h.step hp,ih _ t,ih _ ((Nat.div_le_self _ p).trans_lt t)]
    split <;> ring

lemma eigen_first {v : ℕ → ℂ} (hz : v 0 = 0) (hn : v ≠ 0)
    (he : ∀ p : Nat.Primes, ∃ z : ℂ, heckeShift p.val v = z • v) : v 1 ≠ 0 := by
  intro h
  apply hn
  funext n
  change v n = 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · exact hz
    by_cases e : n = 1
    · exact e ▸ h
    obtain ⟨p,q,d⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨z,b⟩ := he ⟨p,q⟩
    have t := Nat.div_lt_self hp q.one_lt
    have a : v (p*(n/p)) = z * v (n/p) - if p ∣ n/p then v (n/p/p) else 0 :=
      eq_sub_iff_add_eq.mpr (congrFun b (n/p))
    rw [Nat.mul_div_cancel' d,ih _ t,ih _ ((Nat.div_le_self _ p).trans_lt t)] at a
    simpa using a

lemma normalized_data {v : ℕ → ℂ} (hz : v 0 = 0) (hn : v ≠ 0)
    (he : ∀ p : Nat.Primes, ∃ z : ℂ, heckeShift p.val v = z • v) :
    HeckeData ((v 1)⁻¹ • v) := by
  have b := eigen_first hz hn he
  let w := (v 1)⁻¹ • v
  have a : w 1 = 1 := inv_mul_cancel₀ b
  refine ⟨by simp [hz],a,fun p hp => ?_⟩
  obtain ⟨z,e⟩ := he ⟨p,hp⟩
  have f : heckeShift p w = z • w := by
    unfold w
    rw [map_smul,e,smul_comm]
  have t : w p = z := by
    have k := congrFun f 1
    simpa [heckeShift_apply,hp.not_dvd_one,a] using k
  change heckeShift p w = w p • w
  rw [t];exact f

lemma Normalized.data {T u χ} (h : Normalized T u χ) : HeckeData (seen T u) := by
  refine ⟨seen_zero _ _,h.first_value,fun p hp => ?_⟩
  have t := h.prime ⟨p,hp⟩
  change seen T u p = _ at t
  rw [t]
  exact h.shift T ⟨p,hp⟩

end UniformDivisor.Spectral
end
end

/-! ## Hecke Transfer -/

section
/-! Intertwining the two indices of a kernel satisfying Selberg's relation. -/
noncomputable section
namespace UniformDivisor.Spectral
open Finset

lemma prime_dvd_piece {K : ℕ → ℕ → ℂ} (h : SelbergRule K)
    {p n m : ℕ} (pp : 0 < p) (hn : 0 < n) (hm : 0 < m) :
    ∑ d ∈ ((p*n).gcd m).divisors with p ∣ d, K 1 ((p*n/d)*(m/d)) =
      if p ∣ m then K n (m/p) else 0 := by
  split_ifs with hd
  · obtain ⟨k,rfl⟩ := hd
    have hk := Nat.pos_of_mul_pos_left hm
    rw [Nat.mul_div_cancel_left _ pp,h _ _ hn hk,Nat.gcd_mul_left]
    have g := Nat.gcd_pos_of_pos_left k hn
    symm
    apply Finset.sum_bij' (fun d _ => p*d) (fun j _ => j/p)
    · intro d a
      rw [mem_filter,Nat.mem_divisors,Nat.mul_dvd_mul_iff_left pp]
      exact ⟨⟨Nat.dvd_of_mem_divisors a,(Nat.mul_pos pp g).ne'⟩,dvd_mul_right ..⟩
    · intro j a
      obtain ⟨b,c⟩ := mem_filter.mp a
      have d := Nat.dvd_of_mem_divisors b
      have e : p*(j/p) ∣ p*n.gcd k := by rw [Nat.mul_div_cancel' c];exact d
      exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left pp).mp e,g.ne'⟩
    · exact fun _ _ => Nat.mul_div_cancel_left _ pp
    · exact fun _ a => Nat.mul_div_cancel' (mem_filter.mp a).2
    · intro d _
      rw [Nat.mul_div_mul_left _ _ pp,Nat.mul_div_mul_left _ _ pp]
  · apply Finset.sum_eq_zero
    intro d a
    obtain ⟨b,c⟩ := mem_filter.mp a
    exact (hd (dvd_trans c (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors b)).2)).elim

def freePart (K : ℕ → ℕ → ℂ) (p n m : ℕ) :=
  ∑ d ∈ (n.gcd m).divisors with ¬p ∣ d, K 1 (p*(n/d)*(m/d))

lemma prime_free_piece {K : ℕ → ℕ → ℂ} {p n m : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∑ d ∈ ((p*n).gcd m).divisors with ¬p ∣ d, K 1 ((p*n/d)*(m/d)) = freePart K p n m := by
  have e : ((p*n).gcd m).divisors.filter (fun d => ¬p ∣ d) =
      (n.gcd m).divisors.filter (fun d => ¬p ∣ d) := by
    ext d
    by_cases a : p ∣ d
    · simp [a]
    have b := (hp.coprime_iff_not_dvd.mpr a).symm
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,b.dvd_mul_left]
    exact ⟨fun v => ⟨⟨v.1.1,(Nat.gcd_pos_of_pos_left m hn).ne'⟩,a⟩,
      fun v => ⟨⟨v.1.1,(Nat.gcd_pos_of_pos_left m (Nat.mul_pos hp.pos hn)).ne'⟩,a⟩⟩
  rw [e,freePart]
  apply sum_congr rfl
  intro d a
  rw [Nat.mul_div_assoc _ (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors (mem_filter.mp a).1)).1]

lemma freePart_swap (K : ℕ → ℕ → ℂ) (p n m : ℕ) : freePart K p n m = freePart K p m n := by
  rw [freePart,freePart,Nat.gcd_comm]
  apply sum_congr rfl
  intro d _
  rw [mul_right_comm]

lemma SelbergRule.prime_expand {K : ℕ → ℕ → ℂ} (h : SelbergRule K)
    {p n m : ℕ} (hp : p.Prime) (hn : 0 < n) (hm : 0 < m) :
    K (p*n) m = (if p ∣ m then K n (m/p) else 0) + freePart K p n m := by
  rw [h _ _ (Nat.mul_pos hp.pos hn) hm,← sum_filter_add_sum_filter_not _ (fun d => p ∣ d),
    prime_dvd_piece h hp.pos hn hm,prime_free_piece hp hn]

lemma SelbergRule.swap {K : ℕ → ℕ → ℂ} (h : SelbergRule K) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    K n m = K m n := by
  rw [h _ _ hn hm,h _ _ hm hn,Nat.gcd_comm]
  apply sum_congr rfl
  intro d _
  rw [mul_comm]

lemma SelbergRule.prime_move {K : ℕ → ℕ → ℂ} (h : SelbergRule K)
    {p n m : ℕ} (hp : p.Prime) (hn : 0 < n) (hm : 0 < m) :
    K (p*n) m + (if p ∣ n then K (n/p) m else 0) =
    K n (p*m) + (if p ∣ m then K n (m/p) else 0) := by
  rw [h.swap hn (Nat.mul_pos hp.pos hm),h.prime_expand hp hn hm,
    h.prime_expand hp hm hn,freePart_swap K p n m]
  by_cases a : p ∣ n
  · rw [ite_eq_left a,ite_eq_left a,h.swap (pos_quotient hn a) hm]
    ring
  · rw [ite_eq_right a,ite_eq_right a]
    ring

lemma heckeShift_line {k p m : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hm : 0 < m) :
    heckeShift p (holLine k m) =
      holLine k (p*m) + if p ∣ m then holLine k (m/p) else 0 := by
  funext n
  rw [heckeShift_apply,Pi.add_apply]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · by_cases a : p ∣ m <;> simp [holLine,a]
  have e := (holGram_selberg hk).prime_move hp hn hm
  by_cases b : p ∣ n
  · split_ifs with h
    all_goals simp_all only [holLine,ite_eq_right hn.ne',ite_eq_right (Nat.mul_pos hp.pos hn).ne',
      ite_eq_right (pos_quotient hn b).ne',ite_true,ite_false,Pi.zero_apply]
  · split_ifs with h
    all_goals simp_all only [holLine,ite_eq_right hn.ne',ite_eq_right (Nat.mul_pos hp.pos hn).ne',
      ite_true,ite_false,Pi.zero_apply]

end UniformDivisor.Spectral
end
end

/-! ## Hol Packets -/

section
/-! Replace a prime eigenvalue on a Petersson row by the identical prime
eigenvalue on a form that is simultaneously an eigenvector at all primes. -/
noncomputable section
namespace UniformDivisor.Spectral
open Module.End Erdos287.HolomorphicSieve

def holEnvelope (k : ℕ) : Submodule ℂ (ℕ → ℂ) :=
  Submodule.span ℂ { v | ∃ m : ℕ, 0 < m ∧ holLine k m = v }

lemma insideEnvelope (k : ℕ) {m : ℕ} (hm : 0 < m) : holLine k m ∈ holEnvelope k :=
  Submodule.subset_span ⟨m,hm,rfl⟩

lemma envelope_in_range {w : ℕ} (hw : 1 ≤ w) :
    holEnvelope (2*w) ≤ (normalizedQ (2*w)).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  exact holLine_range hw hm

lemma envelope_finite {w : ℕ} (hw : 1 ≤ w) : FiniteDimensional ℂ (holEnvelope (2*w)) := by
  let : FiniteDimensional ℂ (Forms 1 (2*w)) := level_one_finite _
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective (envelope_in_range hw))

lemma holSpace_le_envelope (k : ℕ) {p : ℕ} (hp : p.Prime) : holSpace k p ≤ holEnvelope k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact insideEnvelope k (pow_pos hp.pos _)

def shifts (p : Nat.Primes) := heckeShift p.val

lemma shifts_commute (p q : Nat.Primes) : Commute (shifts p) (shifts q) :=
  heckeShift_comm p.property q.property

lemma envelope_stable {k : ℕ} (hk : 2 ≤ k) : stable shifts (holEnvelope k) := by
  intro p
  suffices holEnvelope k ≤ (holEnvelope k).comap (shifts p) from fun _ a => this a
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  change heckeShift p.val (holLine k m) ∈ holEnvelope k
  rw [heckeShift_line hk p.property hm]
  apply (holEnvelope k).add_mem (insideEnvelope k (Nat.mul_pos p.property.pos hm))
  split
  · next h => exact insideEnvelope k (pos_quotient hm h)
  · exact Submodule.zero_mem _

lemma envelope_zero {w : ℕ} (hw : 1 ≤ w) {v : ℕ → ℂ} (hv : v ∈ holEnvelope (2*w)) :
    v 0 = 0 := by
  obtain ⟨F,rfl⟩ := envelope_in_range hw hv
  rw [normalizedQ_apply,q_zero,zero_div]

theorem hol_packet {w p : ℕ} (hw : 1 ≤ w) (hp : p.Prime) {u : ℕ → ℂ} {μ : ℂ}
    (hu : u ∈ holSpace (2*w) p) (hn : u ≠ 0) (he : heckeShift p u = μ • u) :
    ∃ v ∈ holEnvelope (2*w), HeckeData v ∧ v p = μ := by
  let V := holEnvelope (2*w) ⊓ eigenspace (shifts ⟨p,hp⟩) μ
  have : FiniteDimensional ℂ (holEnvelope (2*w)) := envelope_finite hw
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le
    (show V ≤ holEnvelope (2*w) from inf_le_left)
  have hs : stable shifts V := (envelope_stable (show 2 ≤ 2*w by omega)).inter_eigen
    shifts_commute _ _
  have ne : V ≠ ⊥ := by
    have a : u ∈ V := ⟨holSpace_le_envelope _ hp hu,mem_eigenspace_iff.mpr he⟩
    intro t
    rw [t,Submodule.mem_bot] at a
    exact hn a
  obtain ⟨v,hv,n,e⟩ := common_character shifts shifts_commute V hs ne
  let a := (v 1)⁻¹ • v
  have t : HeckeData a := normalized_data (envelope_zero hw hv.1) n e
  have mem : a ∈ V := V.smul_mem _ hv
  refine ⟨a,mem.1,t,?_⟩
  have l : heckeShift p a = μ • a := mem_eigenspace_iff.mp mem.2
  simpa [heckeShift_apply,hp.not_dvd_one,t.one] using congrFun l 1

end UniformDivisor.Spectral
end
end
