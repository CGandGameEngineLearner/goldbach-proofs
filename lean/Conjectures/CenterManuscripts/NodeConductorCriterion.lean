import Mathlib

/- A multiplier separating two branches determines the discriminant of
a quadratic relation. The argument also works in characteristic two. -/
open MvPolynomial
namespace BranchMatrix

abbrev Axis := Fin 2
abbrev Plane (K : Type) [CommRing K] := MvPolynomial Axis K

variable {K : Type} [Field K]

noncomputable def dx (w : Axis → K) (i : Axis) : Plane K := X i - C (w i)

@[simp] lemma center (w : Axis → K) (i : Axis) : aeval w (dx w i) = 0 := by
  simp [dx]

lemma split (w : Axis → K) (p : Plane K) :
    ∃ a b : Plane K, p = C (aeval w p) + a * dx w 0 + b * dx w 1 := by
  induction p using MvPolynomial.induction_on with
  | C k => exact ⟨0,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [map_add,map_add]
    linear_combination ha + hc
  | mul_X p i hp =>
    obtain ⟨a,b,ha⟩ := hp
    rw [map_mul,aeval_X,map_mul]
    fin_cases i
    · refine ⟨a * X 0 + C (aeval w p), b * X 0, ?_⟩
      dsimp only [Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, dx] at *
      linear_combination X 0 * ha
    · refine ⟨a * X 1, b * X 1 + C (aeval w p), ?_⟩
      dsimp only [Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, dx] at *
      linear_combination X 1 * ha

lemma coefficients (w : Axis → K) {p : Plane K} (hp : aeval w p = 0) :
    ∃ a b : Plane K, p = a * dx w 0 + b * dx w 1 ∧
      aeval w (pderiv 0 p) = aeval w a ∧ aeval w (pderiv 1 p) = aeval w b := by
  obtain ⟨a,b,h⟩ := split w p
  rw [hp,map_zero,zero_add] at h
  refine ⟨a,b,h,?_⟩
  rw [h]
  simp [dx, pderiv_X]

lemma characteristic {R : Type} [CommRing R] [IsDomain R] {a b c d e x y : R}
    (nx : x ≠ 0 ∨ y ≠ 0)
    (h : a*x + b*y = e*x) (k : c*x + d*y = e*y) :
    (e-a)*(e-d) - b*c = 0 := by
  rcases nx with hx|hy
  · apply mul_right_cancel₀ hx
    rw [zero_mul]
    linear_combination -(e-d) * h - b * k
  · apply mul_right_cancel₀ hy
    rw [zero_mul]
    linear_combination -c * h - (e-a) * k

lemma separated {a b c d u v : K} (ne : u ≠ v)
    (h : (u-a)*(u-d) - b*c = 0) (k : (v-a)*(v-d) - b*c = 0) :
    4 * b * c + (a-d)^2 ≠ 0 := by
  have tr : u+v = a+d := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination h - k
  have eq : 4 * b * c + (a-d)^2 = (u-v)^2 := by
    linear_combination -4*h + (3*u-v-a-d) * tr
  rw [eq]
  exact pow_ne_zero _ (sub_ne_zero.mpr ne)


noncomputable def hessian (p : Plane K) : Plane K :=
  pderiv 0 (pderiv 0 p) * pderiv 1 (pderiv 1 p) -
  pderiv 0 (pderiv 1 p) * pderiv 1 (pderiv 0 p)

lemma syzygy (p q : Plane K) (w : Axis → K) :
    aeval w (hessian (p * dx w 1 - q * dx w 0)) =
    -(4 * aeval w (pderiv 1 p) * aeval w (pderiv 0 q) +
      (aeval w (pderiv 0 p) - aeval w (pderiv 1 q))^2) := by
  simp [hessian, dx, pderiv_X]
  ring

lemma hessian_mul (w : Axis → K) {g : Plane K} (h : aeval w g = 0)
    (dh : ∀ i, aeval w (pderiv i g) = 0) (u : Plane K) :
    aeval w (hessian (g*u)) = aeval w (hessian g) * (aeval w u)^2 := by
  simp only [hessian,pderiv_mul,map_add,map_sub,map_mul,h,dh,zero_mul,add_zero]
  ring

/-- An element separating two lifts and carrying the point ideal into
the plane algebra. Its products with the centered coordinates suffice. -/
def Multiplier {R : Type} [CommRing R] [Algebra K R] (t : Axis → R) (w : Axis → K) : Prop :=
  ∃ (e : R) (a b : R →ₐ[K] K), a e ≠ b e ∧
    (∀ i, a (t i) = w i) ∧ (∀ i, b (t i) = w i) ∧
    ∀ i, ∃ p : Plane K, aeval t p = e * (t i - algebraMap K R (w i))

theorem ordinary {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (t : Axis → R) {w : Axis → K} {g : Plane K}
    (nonconstant : ∃ i, t i ≠ algebraMap K R (w i))
    (eqn : ∀ p : Plane K, aeval t p = 0 → g ∣ p)
    (h : aeval w g = 0) (dh : ∀ i, aeval w (pderiv i g) = 0)
    (branch : Multiplier t w) :
    aeval w (hessian g) ≠ 0 := by
  obtain ⟨e,u,v,ne,hu,hv,hm⟩ := branch
  obtain ⟨p,hp⟩ := hm 0
  obtain ⟨q,hq⟩ := hm 1
  have ev (z : R →ₐ[K] K) (hz : ∀ i, z (t i) = w i) (f : Plane K) :
      z (aeval t f) = aeval w f := by
    rw [comp_aeval_apply,show (fun i => z (t i)) = w from funext hz]
  have zp : aeval w p = 0 := by rw [← ev u hu, hp]; simp [hu]
  have zq : aeval w q = 0 := by rw [← ev v hv, hq]; simp [hv]
  obtain ⟨a,b,ep,pa,pb⟩ := coefficients w zp
  obtain ⟨c,d,eq,qc,qd⟩ := coefficients w zq
  have nx : t 0 - algebraMap K R (w 0) ≠ 0 ∨ t 1 - algebraMap K R (w 1) ≠ 0 := by
    obtain ⟨i,hi⟩ := nonconstant
    fin_cases i
    · exact .inl (sub_ne_zero.mpr hi)
    · exact .inr (sub_ne_zero.mpr hi)
  have sep (z : R →ₐ[K] K) (hz : ∀ i, z (t i) = w i) :
      (z e - aeval w a) * (z e - aeval w d) - aeval w b * aeval w c = 0 := by
    have mat :
        (e - aeval t a) * (e - aeval t d) - aeval t b * aeval t c = 0 := by
      apply characteristic nx
      · rw [← hp,ep]
        simp [dx]
      · rw [← hq,eq]
        simp [dx]
    simpa only [map_sub,map_mul,ev z hz,map_zero] using congrArg z mat
  have det := separated ne (sep u hu) (sep v hv)
  obtain ⟨r,hr⟩ := eqn (p * dx w 1 - q * dx w 0) (by
    simp [dx,hp,hq]
    ring)
  have he := syzygy p q w
  rw [hr,hessian_mul w h dh,pa,pb,qc,qd] at he
  intro hz
  rw [hz,zero_mul] at he
  exact (neg_ne_zero.mpr det) he.symm


section Quotient
variable {A M : Type} [CommRing A] [Algebra K A] [AddCommGroup M] [Module A M] [Module K M]

lemma chain (D : Derivation K A M) (π : Plane K →ₐ[K] A) (p : Plane K) :
    D (π p) = π (pderiv 0 p) • D (π (X 0)) + π (pderiv 1 p) • D (π (X 1)) := by
  induction p using MvPolynomial.induction_on with
  | C k =>
    change D (π (algebraMap K (Plane K) k)) = _
    rw [π.commutes,D.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_smul]
    abel
  | mul_X p i hp =>
    rw [map_mul,D.leibniz,hp,pderiv_mul,pderiv_mul]
    fin_cases i <;> simp [pderiv_X] <;> module

lemma invert {x y : M} {a b c d : A}
    (h₁ : a • x + b • y = 0) (h₂ : c • x + d • y = 0)
    (det : IsUnit (a*d-b*c)) : x = 0 ∧ y = 0 := by
  constructor
  · apply det.smul_eq_zero.mp
    calc
      _ = d • (a • x + b • y) - b • (c • x + d • y) := by module
      _ = 0 := by rw [h₁,h₂,smul_zero,smul_zero,sub_zero]
  · apply det.smul_eq_zero.mp
    calc
      _ = a • (c • x + d • y) - c • (a • x + b • y) := by module
      _ = 0 := by rw [h₁,h₂,smul_zero,smul_zero,sub_zero]

lemma unramified (π : Plane K →ₐ[K] A) (surj : Function.Surjective π)
    (g : Plane K) (crit : ∀ i, π (pderiv i g) = 0)
    (det : IsUnit (π (hessian g))) : Algebra.FormallyUnramified K A := by
  let D := KaehlerDifferential.D K A
  have h (i : Axis) := chain D π (pderiv i g)
  simp only [crit, map_zero] at h
  rw [hessian,map_sub,map_mul,map_mul] at det
  obtain ⟨dx₀,dx₁⟩ := invert (h 0).symm (h 1).symm (by rwa [mul_comm (π (pderiv 1 (pderiv 0 g)))])
  have tr : ∀ z, D z = 0 := by
    intro z
    obtain ⟨p,rfl⟩ := surj z
    rw [chain,dx₀,dx₁,smul_zero,smul_zero,zero_add]
  constructor
  have allzero (x : KaehlerDifferential K A) : x = 0 := by
    have hspan : Submodule.span A (Set.range D) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro z ⟨u,rfl⟩
      exact tr u
    change x ∈ (⊥ : Submodule A (KaehlerDifferential K A))
    apply hspan
    rw [show D = KaehlerDifferential.D K A from rfl,KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  exact ⟨fun x y => (allzero x).trans (allzero y).symm⟩
end Quotient

variable {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]

lemma unit_of_nowhere_zero (J : Ideal (Plane K)) (p : Plane K)
    (h : ∀ w ∈ zeroLocus L J, aeval w p ≠ 0) :
    IsUnit (Ideal.Quotient.mk J p) := by
  let T := J ⊔ Ideal.span {p}
  have empty : zeroLocus L T = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact h w (zeroLocus_anti_mono le_sup_left hw)
      (mem_zeroLocus_iff.mp hw p ((show Ideal.span {p} ≤ T from le_sup_right) (Ideal.subset_span (Set.mem_singleton _))))
  have radical : T.radical = ⊤ := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := L), empty,vanishingIdeal_empty]
  have h1 : (1 : Plane K) ∈ T.radical := by rw [radical]; exact Submodule.mem_top
  obtain ⟨n,hn⟩ := h1
  rw [one_pow] at hn
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hn
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hb
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Ideal.Quotient.mk J r,?_⟩
  have eq := congrArg (Ideal.Quotient.mk J) he
  rwa [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add,map_mul,map_one] at eq


lemma radical_jacobian (J : Ideal (Plane K)) (g : Plane K)
    (critical : ∀ i, pderiv i g ∈ J)
    (nodes : ∀ w ∈ zeroLocus L J, aeval w (hessian g) ≠ 0) : J.IsRadical := by
  have inst : Algebra.FormallyUnramified K (Plane K ⧸ J) :=
    unramified (Ideal.Quotient.mkₐ K J) (Ideal.Quotient.mkₐ_surjective K J) g
      (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (critical i))
      (unit_of_nowhere_zero J _ nodes)
  exact (Ideal.isRadical_iff_quotient_reduced J).mpr
    (Algebra.FormallyUnramified.isReduced_of_field K _)

lemma prime_orbit {J : Ideal (Plane K)} (red : J.IsRadical)
    (orbit : ∃ w ∈ zeroLocus L J, ∀ z ∈ zeroLocus L J,
      ∃ σ : L ≃ₐ[K] L, ∀ i, σ (w i) = z i) : J.IsPrime := by
  obtain ⟨w,hw,trans⟩ := orbit
  have eq : J = RingHom.ker (aeval w : Plane K →ₐ[K] L) := by
    ext p
    rw [RingHom.mem_ker]
    constructor
    · exact mem_zeroLocus_iff.mp hw p
    · intro h
      have hv : p ∈ vanishingIdeal K (zeroLocus L J) := by
        refine mem_vanishingIdeal_iff.mpr ?_
        intro z hz
        obtain ⟨σ,hs⟩ := trans z hz
        have a : (fun i => σ.toAlgHom (w i)) = z := funext hs
        rw [← a, ← comp_aeval_apply, h, map_zero]
      rwa [vanishingIdeal_zeroLocus_eq_radical,red.radical] at hv
  rw [eq]
  exact RingHom.ker_isPrime _

theorem conductor_prime {J : Ideal (Plane K)} (g : Plane K)
    (mem : g ∈ J) (critical : ∀ i, pderiv i g ∈ J)
    (orbit : ∃ w ∈ zeroLocus L J, ∀ z ∈ zeroLocus L J,
      ∃ σ : L ≃ₐ[K] L, ∀ i, σ (w i) = z i)
    {R : Type} [CommRing R] [IsDomain R] [Algebra L R] (t : Axis → R)
    (eqn : ∀ p : Plane L, aeval t p = 0 → MvPolynomial.map (algebraMap K L) g ∣ p)
    (branches : ∀ w ∈ zeroLocus L J, Multiplier t w) :
    (∀ w ∈ zeroLocus L J, aeval w (hessian g) ≠ 0) ∧
      Algebra.FormallyUnramified K (Plane K ⧸ J) ∧ J.IsPrime := by
  suffices nodes : ∀ w ∈ zeroLocus L J, aeval w (hessian g) ≠ 0 by
    exact ⟨nodes, unramified (Ideal.Quotient.mkₐ K J) (Ideal.Quotient.mkₐ_surjective K J) g
      (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (critical i)) (unit_of_nowhere_zero J _ nodes),
      prime_orbit (radical_jacobian J g critical nodes) orbit⟩
  intro w hw
  let G := MvPolynomial.map (algebraMap K L) g
  have vanish (p : Plane K) (hp : p ∈ J) :
      aeval w (MvPolynomial.map (algebraMap K L) p) = 0 := by
    rw [aeval_eq_eval,eval_map]
    exact mem_zeroLocus_iff.mp hw p hp
  have hG : aeval w G = 0 := vanish g mem
  have hd (i : Axis) : aeval w (pderiv i G) = 0 := by
    dsimp only [G]
    rw [pderiv_map]
    exact vanish _ (critical i)
  have nc : t 0 ≠ algebraMap L R (w 0) := by
    intro he
    obtain ⟨r,hr⟩ := eqn (dx w 0) (by simp [dx,he])
    have hz := congrArg (fun p => aeval w (pderiv 0 p)) hr
    change aeval w (pderiv 0 (dx w 0)) = aeval w (pderiv 0 (G*r)) at hz
    rw [pderiv_mul,map_add,map_mul,map_mul,hG,hd] at hz
    simp [dx,pderiv_X] at hz
  have det := ordinary t ⟨0,nc⟩ eqn hG hd (branches w hw)
  have eh : hessian G = MvPolynomial.map (algebraMap K L) (hessian g) := by
    simp only [G,hessian,pderiv_map,map_sub,map_mul]
  change aeval w (hessian G) ≠ 0 at det
  rw [eh,aeval_eq_eval,eval_map] at det
  exact det

end BranchMatrix

theorem Conjectures.CenterManuscripts.NodeConductorCriterion : (by
  classical
  exact ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (A : Type) [CommRing A] [IsDomain A] [Algebra L A]
    (t : Fin 2 → A) (g : MvPolynomial (Fin 2) K)
    (J : Ideal (MvPolynomial (Fin 2) K)),
    let Z := MvPolynomial.zeroLocus L J
    let D : Fin 2 → MvPolynomial (Fin 2) K → MvPolynomial (Fin 2) K :=
      fun i f => MvPolynomial.pderiv i f
    g ∈ J →
    (∀ i, D i g ∈ J) →
    (∃ w ∈ Z, ∀ z ∈ Z, ∃ σ : L ≃ₐ[K] L, ∀ i, σ (w i) = z i) →
    (∀ p : MvPolynomial (Fin 2) L, MvPolynomial.aeval t p = 0 →
      MvPolynomial.map (algebraMap K L) g ∣ p) →
    (∀ w ∈ Z, ∃ (e : A) (a b : A →ₐ[L] L), a e ≠ b e ∧
      (∀ i, a (t i) = w i) ∧ (∀ i, b (t i) = w i) ∧
      ∀ i, ∃ p : MvPolynomial (Fin 2) L,
        MvPolynomial.aeval t p = e * (t i - algebraMap L A (w i))) →
    (∀ w ∈ Z, MvPolynomial.aeval w
      (D 0 (D 0 g) * D 1 (D 1 g) - D 0 (D 1 g) * D 1 (D 0 g)) ≠ 0) ∧
    Algebra.FormallyUnramified K (MvPolynomial (Fin 2) K ⧸ J) ∧ J.IsPrime) := by
  intro K L _ _ _ _ A _ _ _ t g J Z D hg hd orbit relations sep
  exact BranchMatrix.conductor_prime g hg hd orbit t relations sep
