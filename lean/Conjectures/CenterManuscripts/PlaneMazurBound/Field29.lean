import Conjectures.CenterManuscripts.PlaneMazurBound.Base

/-!
The sextic field for level 29. Its cubic and quadratic subfields prove
irreducibility directly by the tower law. The rational identities below
give their generators in the power basis of the sextic.
-/

noncomputable section
namespace X29

open NumberField Module Polynomial

def F : ℚ[X] := X^6-4*X^5-12*X^4+2*X^3+8*X^2+8*X-7
def G : ℚ[X] := X^3+X^2+2
def J : ℚ[X] := X^2-X-7
private def FZ : ℤ[X] := X^6-4*X^5-12*X^4+2*X^3+8*X^2+8*X-7
private def GZ : ℤ[X] := X^3+X^2+2
private def JZ : ℤ[X] := X^2-X-7

theorem monic_F : F.Monic := by unfold F; monicity!
theorem monic_G : G.Monic := by unfold G; monicity!
theorem monic_J : J.Monic := by unfold J; monicity!
theorem deg_F : F.natDegree = 6 := by unfold F; compute_degree!
theorem deg_G : G.natDegree = 3 := by unfold G; compute_degree!
theorem deg_J : J.natDegree = 2 := by unfold J; compute_degree!

private theorem monic_FZ : FZ.Monic := by unfold FZ; monicity!
private theorem monic_GZ : GZ.Monic := by unfold GZ; monicity!
private theorem monic_JZ : JZ.Monic := by unfold JZ; monicity!

private theorem cast_FZ : FZ.map (Int.castRingHom ℚ) = F := by simp [FZ,F]
private theorem cast_GZ : GZ.map (Int.castRingHom ℚ) = G := by simp [GZ,G]
private theorem cast_JZ : JZ.map (Int.castRingHom ℚ) = J := by simp [JZ,J]

theorem irred_G : Irreducible G := by
  rw [← cast_GZ]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_GZ.isPrimitive).mp
  have h : GZ.natDegree = 3 := by unfold GZ; compute_degree!
  rw [monic_GZ.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot monic_GZ.ne_zero]
  intro x hx
  have he : x^3+x^2+2 = 0 := by simpa [GZ, IsRoot] using hx
  have hr : ∀ y : ZMod 3, y^3+y^2+2 ≠ 0 := by decide +kernel
  exact hr x (by simpa using congrArg (Int.castRingHom (ZMod 3)) he)

theorem irred_J : Irreducible J := by
  rw [← cast_JZ]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_JZ.isPrimitive).mp
  have h : JZ.natDegree = 2 := by unfold JZ; compute_degree!
  rw [monic_JZ.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot monic_JZ.ne_zero]
  intro x hx
  have he : x^2-x-7 = 0 := by simpa [JZ, IsRoot] using hx
  have hr : ∀ y : ZMod 3, y^2-y-7 ≠ 0 := by decide +kernel
  exact hr x (by simpa using congrArg (Int.castRingHom (ZMod 3)) he)

section
variable {L : Type*} [Field L] [CharZero L]

def thetaAt (x : L) : L :=
  (20*x^5-63*x^4-295*x^3-218*x^2+53*x+221)/58

def omegaAt (x : L) : L :=
  (-21*x^5+85*x^4+259*x^3-93*x^2-379*x-45)/116

theorem thetaAt_cubic (x : L)
    (h : x^6-4*x^5-12*x^4+2*x^3+8*x^2+8*x-7 = 0) :
    thetaAt x ^ 3 + thetaAt x ^ 2 + 2 = 0 := by
  unfold thetaAt
  linear_combination ((8000*x^9-43600*x^8-194260*x^7+402313*x^6+2721947*x^5+
    4950333*x^4+3426786*x^3-1321365*x^2-3591957*x-2002409)/195112)*h

theorem omegaAt_quad (x : L)
    (h : x^6-4*x^5-12*x^4+2*x^3+8*x^2+8*x-7 = 0) :
    omegaAt x ^ 2 - omegaAt x - 7 = 0 := by
  unfold omegaAt
  linear_combination ((441*x^4-1806*x^3-5585*x^2+3042*x+12421)/13456)*h

end

theorem irred_F : Irreducible F := by
  have hu : ¬IsUnit F := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    rw [deg_F] at this
    omega
  obtain ⟨P,hp,hi,hd⟩ := exists_monic_irreducible_factor F hu
  let _ : Fact (Irreducible P) := ⟨hi⟩
  let x := AdjoinRoot.root P
  have he : aeval x F = 0 := (AdjoinRoot.aeval_eq F).trans (AdjoinRoot.mk_eq_zero.mpr hd)
  have hx : x^6-4*x^5-12*x^4+2*x^3+8*x^2+8*x-7 = 0 := by
    simpa only [F,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] using he
  have hg : aeval (thetaAt x) G = 0 := by
    simpa only [G,map_add,map_pow,map_ofNat,aeval_X] using thetaAt_cubic x hx
  have hj : aeval (omegaAt x) J = 0 := by
    simpa only [J,map_sub,map_pow,map_ofNat,aeval_X] using omegaAt_quad x hx
  have d3 := minpoly.degree_dvd (show IsIntegral ℚ (thetaAt x) from ⟨G,monic_G,hg⟩)
  have d2 := minpoly.degree_dvd (show IsIntegral ℚ (omegaAt x) from ⟨J,monic_J,hj⟩)
  have deg : finrank ℚ (AdjoinRoot P) = P.natDegree := by
    rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  rw [← minpoly.eq_of_irreducible_of_monic irred_G hg monic_G,deg_G,deg] at d3
  rw [← minpoly.eq_of_irreducible_of_monic irred_J hj monic_J,deg_J,deg] at d2
  have heq : P = F := eq_of_dvd_of_natDegree_le_of_leadingCoeff hd
    (by rw [deg_F]; have := hi.natDegree_pos; omega)
    (hp.leadingCoeff.trans monic_F.leadingCoeff.symm)
  rwa [← heq]

instance : Fact (Irreducible F) := ⟨irred_F⟩
abbrev K := AdjoinRoot F
def z : K := AdjoinRoot.root F

theorem eval_mk (p : ℚ[X]) : aeval z p = AdjoinRoot.mk F p := AdjoinRoot.aeval_eq p

theorem degree : finrank ℚ K = 6 := by
  rw [(AdjoinRoot.powerBasis monic_F.ne_zero).finrank, AdjoinRoot.powerBasis_dim, deg_F]

theorem root_F : aeval z F = 0 := by rw [eval_mk, AdjoinRoot.mk_eq_zero]

theorem z_sextic : z^6-4*z^5-12*z^4+2*z^3+8*z^2+8*z-7 = 0 := by
  simpa only [F,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] using root_F

def α : 𝓞 K := by
  refine ⟨z,FZ,monic_FZ,?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap ℚ]
  change aeval z (FZ.map (Int.castRingHom ℚ)) = 0
  rw [cast_FZ,root_F]

def θ : 𝓞 K := by
  refine ⟨thetaAt z,GZ,monic_GZ,?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap ℚ]
  change aeval (thetaAt z) (GZ.map (Int.castRingHom ℚ)) = 0
  rw [cast_GZ]
  simpa only [G,map_add,map_pow,map_ofNat,aeval_X] using thetaAt_cubic z z_sextic

def ω : 𝓞 K := by
  refine ⟨omegaAt z,JZ,monic_JZ,?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap ℚ]
  change aeval (omegaAt z) (JZ.map (Int.castRingHom ℚ)) = 0
  rw [cast_JZ]
  simpa only [J,map_sub,map_pow,map_ofNat,aeval_X] using omegaAt_quad z z_sextic

theorem sextic : α^6-4*α^5-12*α^4+2*α^3+8*α^2+8*α-7 = 0 := by
  apply Subtype.ext
  exact z_sextic

theorem cubic : θ^3+θ^2+2 = 0 := by
  apply Subtype.ext
  exact thetaAt_cubic z z_sextic

theorem quad : ω^2-ω-7 = 0 := by
  apply Subtype.ext
  exact omegaAt_quad z z_sextic

theorem expr : 29*α = (22-4*θ+17*θ^2)+ω*(-15+8*θ-5*θ^2) := by
  apply IsFractionRing.injective (𝓞 K) K
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,
    show algebraMap (𝓞 K) K α = z from rfl,
    show algebraMap (𝓞 K) K θ = thetaAt z from rfl,
    show algebraMap (𝓞 K) K ω = omegaAt z from rfl, thetaAt, omegaAt]
  linear_combination ((-42000*z^9+266600*z^8+831655*z^7-3155005*z^6-12717820*z^5-
    11787390*z^4+11024178*z^3+35363684*z^2+33342803*z+15371039)/390224)*z_sextic

theorem expr_sq : 29*α^2 = (151-96*θ+118*θ^2)+ω*(-41+18*θ-33*θ^2) := by
  apply IsFractionRing.injective (𝓞 K) K
  simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,
    show algebraMap (𝓞 K) K α = z from rfl,
    show algebraMap (𝓞 K) K θ = thetaAt z from rfl,
    show algebraMap (𝓞 K) K ω = omegaAt z from rfl, thetaAt, omegaAt]
  linear_combination ((-277200*z^9+1759560*z^8+5488923*z^7-20823033*z^6-83937612*z^5-
    78913622*z^4+76089262*z^3+250736352*z^2+234395831*z+93295867)/390224)*z_sextic

abbrev Vec (R : Type) := (R × R × R) × (R × R × R)

def poly (x : Vec ℤ) : 𝓞 K :=
  (x.1.1:𝓞 K) + (x.1.2.1:𝓞 K)*θ + (x.1.2.2:𝓞 K)*θ^2 +
    ω*((x.2.1:𝓞 K) + (x.2.2.1:𝓞 K)*θ + (x.2.2.2:𝓞 K)*θ^2)

end X29
end

noncomputable section
namespace X29

open NumberField Polynomial Module IntermediateField
open scoped nonZeroDivisors

abbrev L := ℚ⟮(θ:K)⟯

theorem min_theta : minpoly ℚ (θ:K) = G := by
  refine (minpoly.eq_of_irreducible_of_monic irred_G ?_ monic_G).symm
  simp only [G,map_add,map_pow,map_ofNat,aeval_X]
  exact thetaAt_cubic z z_sextic

theorem min_omega : minpoly ℚ (ω:K) = J := by
  refine (minpoly.eq_of_irreducible_of_monic irred_J ?_ monic_J).symm
  simp only [J,map_sub,map_pow,map_ofNat,aeval_X]
  exact omegaAt_quad z z_sextic

theorem degree_L : finrank ℚ L = 3 := by
  rw [adjoin.finrank (IsIntegral.of_finite ℚ (θ:K)), min_theta,deg_G]

theorem degree_KL : finrank L K = 2 := by
  have h := finrank_mul_finrank ℚ L K
  rw [degree_L,degree] at h
  omega

theorem omega_out : (ω:K) ∉ L := by
  intro hw
  let v : L := ⟨ω,hw⟩
  have e : minpoly ℚ v = J :=
    (minpoly.algebraMap_eq (algebraMap L K).injective v).symm.trans min_omega
  have h := minpoly.degree_dvd (IsIntegral.of_finite ℚ v)
  rw [degree_L,e,deg_J] at h
  omega

theorem norm_cubic (x : 𝓞 K) (p : ℚ[X]) (hm : p.Monic) (hd : p.natDegree = 3)
    (hi : Irreducible p) (he : aeval (x:K) p = 0) :
    (Algebra.norm ℤ x : ℚ) = (p.coeff 0)^2 := by
  let y := (x:K)
  have hy : IsIntegral ℚ y := ⟨p,hm,he⟩
  have e : minpoly ℚ y = p := (minpoly.eq_of_irreducible_of_monic hi he hm).symm
  have d : finrank ℚ⟮y⟯ K = 2 := by
    have h := finrank_mul_finrank ℚ ℚ⟮y⟯ K
    rw [adjoin.finrank hy,e,hd,degree] at h
    omega
  have hgen := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hy)
  rw [adjoin.powerBasis_gen,adjoin.powerBasis_dim,minpoly_gen,e,hd] at hgen
  change algebraMap ℤ ℚ (Algebra.norm ℤ x) = _
  rw [← Algebra.norm_localization (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
  change Algebra.norm ℚ y = _
  rw [Algebra.norm_eq_norm_adjoin ℚ y,d,hgen]
  ring

theorem norm_theta : Algebra.norm ℤ θ = 4 := by
  have h := norm_cubic θ G monic_G deg_G irred_G
    (by rw [← min_theta]; exact minpoly.aeval _ _)
  norm_num [G,coeff_X_pow] at h
  exact_mod_cast h

theorem norm_succ : Algebra.norm ℤ (1+θ) = 4 := by
  have he : θ^2*(1+θ) = -2 := by linear_combination cubic
  have h := congrArg (Algebra.norm ℤ) he
  have h2 := Algebra.norm_algebraMap (S:=𝓞 K) (-2:ℤ)
  rw [map_neg,map_ofNat,NumberField.RingOfIntegers.rank,degree] at h2
  rw [map_mul,map_pow,norm_theta,h2] at h
  linarith only [h]

theorem norm_alpha : Algebra.norm ℤ α = -7 := by
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (AdjoinRoot.powerBasis monic_F.ne_zero)
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic monic_F,AdjoinRoot.powerBasis_dim,deg_F] at hn
  apply RingHom.injective_int (algebraMap ℤ ℚ)
  rw [← Algebra.norm_localization (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
  refine hn.trans ?_
  norm_num [F,coeff_X_pow]

theorem norm_by_three (x : 𝓞 K) (a b c : ℤ)
    (he : x^3 + (a:𝓞 K)*x^2 + (b:𝓞 K)*x + c = 0)
    (hr : ∀ y : ZMod 3, y^3+(a:ZMod 3)*y^2+(b:ZMod 3)*y+c ≠ 0) :
    Algebra.norm ℤ x = c^2 := by
  let q := X^3+C a*X^2+C b*X+C c
  let p := X^3+C (a:ℚ)*X^2+C (b:ℚ)*X+C (c:ℚ)
  have hq : q.Monic := by unfold q; monicity!
  have hm : p.Monic := by unfold p; monicity!
  have hd : p.natDegree = 3 := by unfold p; compute_degree!
  have hi : Irreducible p := by
    rw [show p = q.map (Int.castRingHom ℚ) by simp [q,p]]
    apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp
    have h : q.natDegree = 3 := by unfold q; compute_degree!
    rw [hq.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      roots_eq_zero_iff_not_isRoot hq.ne_zero]
    intro r hh
    have he' : r^3 + a*r^2 + b*r + c = 0 := by simpa [q,IsRoot] using hh
    exact hr r (by simpa using congrArg (Int.castRingHom (ZMod 3)) he')
  have hp : aeval (x:K) p = 0 := by
    simpa only [p,map_add,map_mul,map_pow,map_intCast,aeval_X,map_zero,
      show algebraMap (𝓞 K) K x = (x:K) from rfl] using congrArg (algebraMap (𝓞 K) K) he
  have hn := norm_cubic x p hm hd hi hp
  simp [p,coeff_X_pow] at hn
  exact_mod_cast hn

end X29
end

/-!
The order generated by θ and ω is saturated at two. Reduction at the two
primes first fixes the coefficients modulo the nilpotent θ+θ², whose
square is −2(θ+1). This eliminates the remaining denominator.
-/

noncomputable section
namespace X29

open NumberField Polynomial Module IntermediateField
open scoped nonZeroDivisors

private theorem not_norm_two (P : Ideal (𝓞 K)) (h : Ideal.absNorm P = 2) : False := by
  have hp : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [Nat.irreducible_iff_prime,h]; decide)
  have hp0 : P ≠ ⊥ := by intro e; simp [e] at h
  let _ : P.IsMaximal := hp.isMaximal hp0
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  rw [Ideal.absNorm_eq_natCard] at h
  let _ : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  let q := Ideal.Quotient.mk P
  have h2 : (2:𝓞 K ⧸ P) = 0 := by
    have hm := Ideal.absNorm_mem P
    rw [Ideal.absNorm_eq_natCard,h] at hm
    have e : q (2:𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rwa [map_ofNat] at e
  have eq := FiniteField.pow_card (q ω)
  rw [← Nat.card_eq_fintype_card,h] at eq
  have hw : q ω^2-q ω-7=0 := by
    simpa only [map_sub,map_pow,map_ofNat,map_zero] using congrArg q quad
  exact one_ne_zero (show (1:𝓞 K ⧸ P)=0 by linear_combination eq - hw - 3*h2)

private theorem prime_four {x : 𝓞 K} (h : Algebra.norm ℤ x = 4) : Prime x := by
  let I := Ideal.span {x}
  have hn : Ideal.absNorm I = 4 := by norm_num [I,Ideal.absNorm_span_singleton,h]
  have hi : Irreducible I := by
    refine irreducible_iff.mpr ⟨?_,?_⟩
    · intro hu
      have := hu.map (Ideal.absNorm : Ideal (𝓞 K) →*₀ ℕ)
      rw [hn,Nat.isUnit_iff] at this
      omega
    intro A B e
    rw [e,map_mul] at hn
    have ha : Ideal.absNorm A ∣ 4 := ⟨_,hn.symm⟩
    have hb : Ideal.absNorm B ∣ 4 := ⟨_,(mul_comm _ _).trans hn |>.symm⟩
    have hc : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a ≠ 2 → a*b=4 → a=1 ∨ b=1 := by
      intro a b ha hb h2 h
      interval_cases a <;> omega
    rw [Ideal.isUnit_iff,Ideal.isUnit_iff,← Ideal.absNorm_eq_one_iff,← Ideal.absNorm_eq_one_iff]
    exact hc _ _ (Nat.le_of_dvd (by decide) ha) (Nat.le_of_dvd (by decide) hb)
      (not_norm_two A) hn
  have hx : x ≠ 0 := by intro e; simp [e] at h
  exact (Ideal.span_singleton_prime hx).mp
    (Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi))

theorem prime_theta : Prime θ := prime_four norm_theta
theorem prime_succ : Prime (1+θ) := prime_four norm_succ

namespace Basis

private def ev (x : ℚ × ℚ × ℚ) : K :=
  x.1 + (x.2.1:K) * θ + (x.2.2:K) * (θ:K)^2

private theorem ev_mem (x : ℚ × ℚ × ℚ) : ev x ∈ L := by
  have hθ : (θ:K) ∈ L := mem_adjoin_simple_self ℚ _
  have hc (r : ℚ) : (r:K) ∈ L := by
    simpa only [eq_ratCast] using L.algebraMap_mem r
  exact L.add_mem (L.add_mem (hc _) (L.mul_mem (hc _) hθ)) (L.mul_mem (hc _) (show (θ:K)^2 ∈ L by rw [sq]; exact L.mul_mem hθ hθ))

private theorem ev_zero (x : ℚ × ℚ × ℚ) (h : ev x = 0) : x = 0 := by
  rcases x with ⟨a,b,c⟩
  let q := C a + C b*X + C c*X^2
  have he : aeval (θ:K) q = 0 := by
    simpa only [q,map_add,map_mul,map_pow,aeval_C,eq_ratCast,aeval_X,ev] using h
  have hd := minpoly.dvd ℚ (θ:K) he
  have hq : q = 0 := by
    by_contra h0
    have hle := natDegree_le_of_dvd hd h0
    rw [min_theta,deg_G] at hle
    have h2 : q.natDegree ≤ 2 := by unfold q; compute_degree!
    omega
  have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hq
  have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) hq
  have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) hq
  norm_num [q,coeff_C,coeff_X,coeff_X_pow] at h0 h1 h2
  rw [h0,h1,h2]
  rfl

private def evalMap : Vec ℚ →ₗ[ℚ] K where
  toFun x := ev x.1 + (ω:K)*ev x.2
  map_add' := by intros; simp [ev]; ring
  map_smul' := by intros; simp [ev,Algebra.smul_def]; ring

private theorem eval_inj : Function.Injective evalMap := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  change ev x + (ω:K)*ev y = 0 at h
  have hy : ev y = 0 := by
    by_contra he
    have heq : (ω:K) = -(ev x) / ev y := (eq_div_iff he).mpr (by linear_combination h)
    apply omega_out
    rw [heq]
    exact L.div_mem (L.neg_mem (ev_mem x)) (ev_mem y)
  rw [hy,mul_zero,add_zero] at h
  rw [ev_zero _ hy,ev_zero _ h]
  rfl

private theorem eval_surj : Function.Surjective evalMap := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp eval_inj
  simp [Vec,finrank_prod,degree]

private def ratVec (x : Vec ℤ) : Vec ℚ :=
  ((x.1.1,x.1.2.1,x.1.2.2),(x.2.1,x.2.2.1,x.2.2.2))

private theorem eval_poly (x : Vec ℤ) :
    evalMap (ratVec x) = algebraMap (𝓞 K) K (poly x) := by
  simp [evalMap,ev,ratVec,poly]

theorem poly_injective : Function.Injective poly := by
  rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ ⟨⟨g,h,i⟩,⟨j,k,l⟩⟩ hxy
  have h := congrArg (algebraMap (𝓞 K) K) hxy
  rw [← eval_poly,← eval_poly] at h
  simpa [ratVec] using eval_inj h

theorem exists_rep (x : 𝓞 K) : ∃ n : ℤ, n ≠ 0 ∧ ∃ y : Vec ℤ, (n:𝓞 K)*x = poly y := by
  obtain ⟨⟨⟨a,b,c⟩,⟨d,e,f⟩⟩,hx⟩ := eval_surj (x:K)
  obtain ⟨⟨n,hn⟩,hp⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰
    (![a,b,c,d,e,f] : Fin 6 → ℚ)
  choose v hv using hp
  refine ⟨n,nonZeroDivisors.ne_zero hn,((v 0,v 1,v 2),(v 3,v 4,v 5)),?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_mul,map_intCast,← eval_poly]
  have hvec : ratVec ((v 0,v 1,v 2),(v 3,v 4,v 5)) =
      (n:ℚ) • (((a,b,c),(d,e,f)) : Vec ℚ) := by
    have h (i : Fin 6) : (v i:ℚ) = (n:ℚ) * (![a,b,c,d,e,f] : Fin 6 → ℚ) i := by
      simpa [zsmul_eq_mul] using hv i
    simp [ratVec,h]
  rw [hvec,map_smul,hx,Algebra.smul_def]
  simp

private theorem pair_even {R : Type*} [Field R] {w : R}
    (h2 : (2:R)=0) (hw : w^2-w-7=0) (a b : ℤ) (h : (a:R)+w*b=0) :
    2 ∣ a ∧ 2 ∣ b := by
  let _ : CharP R 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  have e : ((a^2+a*b-7*b^2:ℤ):R) = 0 := by
    push_cast
    linear_combination ((a:R)+(1-w)*b)*h + (b:R)^2 * hw
  have he := (CharP.intCast_eq_zero_iff R 2 _).mp e
  have hmod : ((a^2+a*b-7*b^2:ℤ):ZMod 2)=0 :=
    (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mpr he
  push_cast at hmod
  have hcase : ∀ u v : ZMod 2, u^2+u*v-7*v^2=0 → u=0 ∧ v=0 := by decide +kernel
  obtain ⟨ha,hb⟩ := hcase a b hmod
  exact ⟨(CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mp ha,
    (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mp hb⟩

private theorem two_div (y : Vec ℤ) (h : (2:𝓞 K) ∣ poly y) :
    ∃ z : Vec ℤ, poly y = 2*poly z := by
  rcases y with ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  obtain ⟨u,hu⟩ := h
  let P : Ideal (𝓞 K) := Ideal.span {θ}
  let Q : Ideal (𝓞 K) := Ideal.span {1+θ}
  let _ : P.IsMaximal := ((Ideal.span_singleton_prime prime_theta.ne_zero).mpr
    prime_theta).isMaximal (by simp [prime_theta.ne_zero])
  let _ : Q.IsMaximal := ((Ideal.span_singleton_prime prime_succ.ne_zero).mpr
    prime_succ).isMaximal (by simp [prime_succ.ne_zero])
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let _ : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  let p := Ideal.Quotient.mk P
  let q := Ideal.Quotient.mk Q
  have pt : p θ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have qt : q θ = -1 := by
    have h : q (1+θ) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_add,map_one] at h
    linear_combination h
  have p2 : (2 : 𝓞 K ⧸ P) = 0 := by
    simpa only [map_add,map_pow,map_ofNat,pt,zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0),zero_add,map_zero] using congrArg p cubic
  have q2 : (2 : 𝓞 K ⧸ Q) = 0 := by
    have h := congrArg q cubic
    rw [map_add,map_add,map_pow,map_pow,map_ofNat,qt,map_zero] at h
    linear_combination h
  have pw : p ω^2 - p ω - 7 = 0 := by
    simpa only [map_sub,map_pow,map_ofNat,map_zero] using congrArg p quad
  have qw : q ω^2 - q ω - 7 = 0 := by
    simpa only [map_sub,map_pow,map_ofNat,map_zero] using congrArg q quad
  have hp : p (poly ((a,b,c),(d,e,f))) = 0 := by rw [hu,map_mul,map_ofNat,p2,zero_mul]
  have hq : q (poly ((a,b,c),(d,e,f))) = 0 := by rw [hu,map_mul,map_ofNat,q2,zero_mul]
  obtain ⟨⟨A,hA⟩,⟨D,hD⟩⟩ := pair_even p2 pw a d (by simpa [poly,pt] using hp)
  obtain ⟨⟨B,hB⟩,⟨E,hE⟩⟩ := pair_even q2 qw (a-b+c) (d-e+f) (by
    simp only [poly,map_add,map_mul,map_intCast,map_pow,qt] at hq
    push_cast
    linear_combination hq)
  have hb : b = 2*(A-B)+c := by omega
  have he : e = 2*(D-E)+f := by omega
  let v := u - poly ((A,A-B,0),(D,D-E,0))
  have hv : (θ+θ^2)*((c:𝓞 K)+ω*f) = 2*v := by
    unfold v
    unfold poly at hu ⊢
    rw [hb,he,hA,hD] at hu
    push_cast at hu ⊢
    linear_combination hu
  have hd : (θ+θ^2)^2 = -2*(θ+1) := by linear_combination (θ+1)*cubic
  have hv2 : (θ+1)*((c:𝓞 K)+ω*f)^2 = -2*v^2 := by
    have h := congrArg (fun z => z^2) hv
    change ((θ+θ^2)*((c:𝓞 K)+ω*f))^2 = (2*v)^2 at h
    rw [mul_pow,hd] at h
    apply mul_left_cancel₀ (show (2:𝓞 K) ≠ 0 by norm_num)
    linear_combination -h
  have hc : (c:𝓞 K ⧸ P)+p ω*f = 0 := by
    apply eq_zero_of_pow_eq_zero (n:=2)
    have h := congrArg p hv2
    simpa only [map_mul,map_neg,map_ofNat,map_add,map_pow,map_one,map_intCast,pt,p2,
      zero_add,one_mul,neg_zero,zero_mul] using h
  obtain ⟨⟨C,hC⟩,⟨F,hF⟩⟩ := pair_even p2 pw c f hc
  refine ⟨((A,A-B+C,C),(D,D-E+F,F)),?_⟩
  unfold poly
  rw [hb,he,hA,hD,hC,hF]
  push_cast
  ring

theorem odd_rep (x : 𝓞 K) : ∃ n : ℤ, Odd n ∧ ∃ y : Vec ℤ, (n:𝓞 K)*x = poly y := by
  classical
  let P (m : ℕ) := ∃ n : ℤ, n.natAbs = m ∧ n ≠ 0 ∧ ∃ y : Vec ℤ, (n:𝓞 K)*x = poly y
  have h : ∃ m, P m := by
    obtain ⟨n,hn,hy⟩ := exists_rep x
    exact ⟨n.natAbs,n,rfl,hn,hy⟩
  obtain ⟨n,hn,hn0,y,hy⟩ := Nat.find_spec h
  refine ⟨n,?_,y,hy⟩
  by_contra h1
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp h1)
  rw [hk,Int.cast_mul,Int.cast_ofNat,mul_assoc] at hy
  obtain ⟨z,hz⟩ := two_div y ⟨_,hy.symm⟩
  have hk0 : k ≠ 0 := by intro h; apply hn0; rw [hk,h,mul_zero]
  have he : (k:𝓞 K)*x = poly z :=
    mul_left_cancel₀ (show (2:𝓞 K) ≠ 0 by norm_num) (hy.trans hz)
  have hm := Nat.find_min' h (show P k.natAbs from ⟨k,rfl,hk0,z,he⟩)
  rw [hk,Int.natAbs_mul] at hn
  have hk' := Int.natAbs_pos.mpr hk0
  norm_num at hn
  omega

end Basis

theorem poly_inj : Function.Injective poly := Basis.poly_injective

theorem repr (x : 𝓞 K) : ∃ n : ℤ, Odd n ∧ ∃ y : Vec ℤ, (n:𝓞 K)*x = poly y :=
  Basis.odd_rep x

end X29
end

/- The unit-index computation uses the finite-index identity of
MazurThirteenRationalLocus.Index. -/
noncomputable section
namespace X29

open NumberField NumberField.InfinitePlace Module Polynomial

private theorem unique_real_cubic {x y : ℝ}
    (hx : x^3+x^2+2=0) (hy : y^3+y^2+2=0) : x = y := by
  have neg (t : ℝ) (h : t^3+t^2+2=0) : t < -1 := by
    by_contra! hn
    nlinarith only [h,show 0 ≤ t^2*(t+1) from mul_nonneg (sq_nonneg _) (by linarith)]
  have h1 := neg x hx
  have h2 := neg y hy
  have hxy : 0 < x^2+x*y+y^2+x+y := by
    nlinarith only [h1,h2,mul_pos_of_neg_of_neg (show x<0 by linarith) (show y<0 by linarith),
      sq_nonneg (x+1),sq_nonneg (y+1)]
  have he : (x-y)*(x^2+x*y+y^2+x+y) = 0 := by linear_combination hx-hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hxy.ne')

private theorem unique_real_quad {x y : ℝ}
    (hx : x^2-x-7=0) (hy : y^2-y-7=0) (he : decide (x<0) = decide (y<0)) :
    x = y := by
  have h : (x-y)*(x+y-1)=0 := by linear_combination hx-hy
  rcases mul_eq_zero.mp h with h|h
  · exact sub_eq_zero.mp h
  have hp : 0 ≤ x*y := by
    by_cases h1 : x < 0
    · have h2 : y < 0 := by simpa [h1] using he
      exact (mul_pos_of_neg_of_neg h1 h2).le
    · have h2 : ¬y < 0 := by simpa [h1] using he
      exact mul_nonneg (le_of_not_gt h1) (le_of_not_gt h2)
  nlinarith only [hp,hx,congrArg (fun v => x*v) h]

private theorem real_hom_ext {f g : K →+* ℝ}
    (he : decide (f ω < 0) = decide (g ω < 0)) : f = g := by
  have hθ (q : K →+* ℝ) : q θ^3 + q θ^2 + 2 = 0 := by
    simpa only [map_add,map_pow,map_ofNat,map_zero] using
      congrArg q (show (θ:K)^3+(θ:K)^2+2=0 from thetaAt_cubic z z_sextic)
  have hω (q : K →+* ℝ) : q ω^2-q ω-7 = 0 := by
    simpa only [map_sub,map_pow,map_ofNat,map_zero] using
      congrArg q (show (ω:K)^2-ω-7=0 from omegaAt_quad z z_sextic)
  have ht := unique_real_cubic (hθ f) (hθ g)
  have hw := unique_real_quad (hω f) (hω g) he
  have ha (q : K →+* ℝ) :
      29*q z = (22-4*q θ+17*q θ^2)+q ω*(-15+8*q θ-5*q θ^2) := by
    have hh : 29*z = (22-4*(θ:K)+17*(θ:K)^2)+(ω:K)*(-15+8*(θ:K)-5*(θ:K)^2) :=
      congrArg (fun u : 𝓞 K => (u:K)) expr
    simpa only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] using congrArg q hh
  have hz : f z = g z := by
    have hf := ha f
    rw [ht,hw,← ha g] at hf
    exact mul_left_cancel₀ (by norm_num : (29:ℝ) ≠ 0) hf
  have hm : f.comp (AdjoinRoot.mk F) = g.comp (AdjoinRoot.mk F) :=
    Polynomial.ringHom_ext' (Subsingleton.elim _ _) hz
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  exact DFunLike.congr_fun hm p

theorem real_places : nrRealPlaces K = 2 := by
  classical
  let S := {f : K →+* ℂ // ComplexEmbedding.IsReal f}
  let tag (f : S) := decide (f.2.embedding ω < 0)
  have hin : Function.Injective tag := by
    intro f g h
    have hfg : f.2.embedding = g.2.embedding := real_hom_ext h
    apply Subtype.ext
    apply RingHom.ext
    intro t
    simpa using congrArg (fun q : K →+* ℝ => (q t : ℂ)) hfg
  have hup : nrRealPlaces K ≤ 2 := by
    rw [← card_real_embeddings]
    simpa using Fintype.card_le_of_injective tag hin
  have hlo : 0 < nrRealPlaces K := by
    rw [← card_real_embeddings]
    let p (x : ℝ) := x^6-4*x^5-12*x^4+2*x^3+8*x^2+8*x-7
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 8 by norm_num)
      (show ContinuousOn p (Set.Icc 0 8) from
        (show Continuous p by unfold p; fun_prop).continuousOn)
      (show 0 ∈ Set.Icc (p 0) (p 8) by norm_num [p])
    have he : aeval x F = 0 := by
      simpa only [F,p,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] using hx
    let f : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) x he
    refine Fintype.card_pos_iff.mpr ⟨⟨Complex.ofRealHom.comp f,?_⟩⟩
    apply ComplexEmbedding.isReal_iff.mpr
    apply RingHom.ext
    intro y
    simp [ComplexEmbedding.conjugate_coe_eq]
  have h := card_add_two_mul_card_eq_rank K
  rw [degree] at h
  omega

theorem complex_places : nrComplexPlaces K = 2 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [degree,real_places] at h
  omega

private theorem sqker (L : Type*) [Field L] [NumberField L] :
    Nat.card (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker = 2 := by
  classical
  let D := (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker
  let f : Bool → D := fun b =>
    if b then ⟨Additive.ofMul (-1 : (𝓞 L)ˣ), show ((-1 : (𝓞 L)ˣ)^2) = 1 by simp⟩
    else ⟨0, by simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      have h' := congrArg (fun z : D => (z.1.toMul : 𝓞 L)) h
      cases b <;> cases c <;> norm_num [f] at *
    · intro z
      have hz : z.1.toMul ^ 2 = 1 := z.property
      have hsq : (z.1.toMul : 𝓞 L)^2 = 1 := by
        simpa using congrArg (fun x : (𝓞 L)ˣ => (x : 𝓞 L)) hz
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact ⟨false, Subtype.ext (Additive.toMul.injective (Units.ext h.symm))⟩
      · exact ⟨true, Subtype.ext (Additive.toMul.injective (Units.ext h.symm))⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp)

theorem sqIndex : Nat.card (Units.modPow (𝓞 K) 2) = 16 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [complex_places, degree] at h
  have hr : NumberField.Units.rank K = 3 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, complex_places]
    omega
  let : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have hi := AddSubgroup.index_range_nsmul_of_fg
    (Additive (𝓞 K)ˣ) (by decide : (2:ℕ) ≠ 0)
  rw [NumberField.Units.finrank_eq, hr, sqker K] at hi
  change (nsmulAddMonoidHom (α := Additive (𝓞 K)ˣ) 2).range.index = 16
  norm_num at hi ⊢
  exact hi

end X29
end
