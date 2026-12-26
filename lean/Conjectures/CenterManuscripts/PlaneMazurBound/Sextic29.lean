import Conjectures.CenterManuscripts.PlaneMazurBound.Field29
import Conjectures.CenterManuscripts.PlaneMazurBound.Models
import Conjectures.CenterManuscripts.PlaneMazurBound.Squares23

noncomputable section
namespace Level29
open Polynomial NumberField Module
open X29 (K z z_sextic eval_mk α)
open Level23 (N n_eq n_square n_pad)
open scoped nonZeroDivisors

theorem deg_F6 : F.natDegree = 6 := by unfold F; compute_degree!

def ix : K := z⁻¹

theorem nz : z ≠ 0 := by
  intro h
  have hz := z_sextic
  rw [h] at hz
  norm_num at hz

theorem ix_mul : ix * z = 1 := inv_mul_cancel₀ nz

def Generates (f : ℚ[X]) (x : K) : Prop :=
  f.natDegree = 6 ∧ aeval x f = 0 ∧ ∃ q : ℚ[X], aeval x q = z

theorem gen_ix : Generates F ix := by
  refine ⟨deg_F6,?_,4+12*X-2*X^2-8*X^3-8*X^4+7*X^5,?_⟩
  · simp only [F, map_add,map_sub,map_mul,map_pow,aeval_X,map_one,map_ofNat,ix]
    field_simp [nz]
    linear_combination z_sextic
  · simp only [map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,ix]
    field_simp [nz]
    linear_combination -z_sextic

variable {f : ℚ[X]} {x : K}

theorem Generates.surj (h : Generates f x) (y : K) :
    ∃ p : ℚ[X], aeval x p = y := by
  obtain ⟨q,hq⟩ := h.2.2
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (g := X29.F) y
  exact ⟨p.comp q, by rw [aeval_comp,hq,eval_mk,hp]⟩

theorem Generates.equiv (h : Generates f x) :
    ∃ e : AdjoinRoot f ≃ₐ[ℚ] K, ∀ p : ℚ[X], e (AdjoinRoot.mk f p) = aeval x p := by
  have fn : f ≠ 0 := fun e => by have := h.1; simp [e] at this
  let _ : Module.Finite ℚ (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux fn)
  let m := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) x (by
    rw [Algebra.toRingHom_ofId,← aeval_def]; exact h.2.1)
  have me (p) : m (AdjoinRoot.mk f p) = aeval x p := by
    unfold m
    rw [AdjoinRoot.liftAlgHom_mk,Algebra.toRingHom_ofId,← aeval_def]
  have hs : Function.Surjective m := by
    intro y
    obtain ⟨p,hp⟩ := h.surj y
    exact ⟨AdjoinRoot.mk f p,(me p).trans hp⟩
  have hi : Function.Injective m := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := m.toLinearMap) ?_).mpr hs
    rw [(AdjoinRoot.powerBasis fn).finrank,AdjoinRoot.powerBasis_dim,h.1,X29.degree]
  exact ⟨AlgEquiv.ofBijective m ⟨hi,hs⟩,me⟩

theorem Generates.dvd (h : Generates f x) (p : ℚ[X]) :
    f ∣ p ↔ aeval x p = 0 := by
  obtain ⟨e,he⟩ := h.equiv
  rw [←he,← AdjoinRoot.mk_eq_zero,map_eq_zero_iff e e.injective]

theorem Generates.prime (h : Generates f x) : Prime f := by
  refine ⟨fun e => by have := h.1; simp [e] at this,
    not_isUnit_of_natDegree_pos _ (by rw [h.1]; decide),?_⟩
  intro a b hd
  rw [h.dvd,map_mul,mul_eq_zero] at hd
  rwa [h.dvd,h.dvd]

theorem Generates.norm (h : Generates f x) (p : ℚ[X]) :
    Algebra.norm ℚ (aeval x p) = N f p := by
  have fn : f ≠ 0 := fun e => by have := h.1; simp [e] at this
  have fi := inv_ne_zero (leadingCoeff_ne_zero.mpr fn)
  have hm : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [mul_comm]; exact monic_mul_leadingCoeff_inv fn
  have hh : Generates (C f.leadingCoeff⁻¹ * f) x :=
    ⟨by rw [natDegree_C_mul fi,h.1],by rw [map_mul,h.2.1,mul_zero],h.2.2⟩
  obtain ⟨e,he⟩ := hh.equiv
  rw [←he,Algebra.norm_eq_of_algEquiv,AdjoinRoot.norm_mk_eq_resultant hm,
    natDegree_C_mul fi,resultant_C_mul_left,N,inv_pow,div_eq_mul_inv,mul_comm]


theorem coprime_F {w : ℚ[X]} (hw : w.natDegree = 2) : IsCoprime F w := by
  have hn : w ≠ 0 := fun e => by simp [e] at hw
  apply gen_ix.prime.irreducible.coprime_iff_not_dvd.mpr
  intro hd
  have := natDegree_le_of_dvd hd hn
  rw [deg_F6,hw] at this
  omega

variable {W V : ℚ[X]} {ξ : 𝓞 K} {a b c : ℤ} {k : ℚ}

theorem n_square_one (hw : W.natDegree = 2) (he : W ∣ F-V^2) :
    N F W ≠ 0 ∧ IsSquare (N F W) := by
  have wn : W ≠ 0 := fun e => by simp [e] at hw
  have fn : F ≠ 0 := fun e => by simpa [e] using deg_F6
  refine ⟨div_ne_zero (resultant_ne_zero _ _ (coprime_F hw))
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr fn)),W.leadingCoeff^3*N W V/F.leadingCoeff,?_⟩
  have h := n_pad (f := W) (g := F) wn le_rfl
  rw [n_eq wn he,n_square wn] at h
  unfold N at h ⊢
  rw [resultant_comm,h,hw,deg_F6]
  ring

def liftK (a : 𝓞 K) : K := algebraMap (𝓞 K) K a

theorem lift_coord (hx : x * liftK ξ = 1)
    (hw : C k*W = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2) :
    liftK ((a : 𝓞 K)+b*ξ+c*ξ^2) = liftK ξ ^ 2 * (algebraMap ℚ K k * aeval x W) := by
  have he := congrArg (aeval x) hw
  simp only [map_mul,map_add,map_pow,aeval_C,aeval_X,map_intCast] at he
  rw [he]
  have h : liftK ((a : 𝓞 K)+b*ξ+c*ξ^2) = (a:K)+b*liftK ξ+c*liftK ξ^2 := by
    simp only [liftK,map_add,map_mul,map_intCast,map_pow]
  rw [h]
  linear_combination -((b:K)*liftK ξ+a*(x*liftK ξ+1))*hx

theorem lift_norm (hf : Generates f x) (hx : x * liftK ξ = 1)
    (hw : C k*W = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2) :
    (Algebra.norm ℤ ((a : 𝓞 K)+b*ξ+c*ξ^2) : ℚ) =
    Algebra.norm ℚ (liftK ξ) ^ 2 * (k^6 * N f W) := by
  rw [← show algebraMap ℤ ℚ (Algebra.norm ℤ ((a : 𝓞 K)+b*ξ+c*ξ^2)) =
    (Algebra.norm ℤ ((a : 𝓞 K)+b*ξ+c*ξ^2) : ℚ) from rfl,
    ← Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ)]
  change Algebra.norm ℚ (liftK _) = _
  rw [lift_coord hx hw,map_mul,map_pow,map_mul,hf.norm,Algebra.norm_algebraMap,X29.degree]



theorem norm_single (hw : W.natDegree = 2) (he : W ∣ F-V^2) (hk : k ≠ 0)
    (hp : C k*W = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2) :
    (Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2) : ℚ) ≠ 0 ∧
    IsSquare (Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2) : ℚ) := by
  have hx : ix * liftK α = 1 := ix_mul
  have nx : Algebra.norm ℚ (liftK α) ≠ 0 := by
    have h := congrArg (Algebra.norm ℚ) hx
    rw [map_mul,map_one] at h
    exact right_ne_zero_of_mul (ne_zero_of_eq_one h)
  rw [lift_norm gen_ix hx hp]
  obtain ⟨hn,t,ht⟩ := n_square_one hw he
  exact ⟨mul_ne_zero (pow_ne_zero _ nx) (mul_ne_zero (pow_ne_zero _ hk) hn),
    Algebra.norm ℚ (liftK α)*k^3*t,by rw [ht];ring⟩

theorem root_mod (hf : Generates f x) (hx : x * liftK ξ = 1)
    (hp : C k*W = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2)
    (d : ℤ) (hs : IsSquare ((d:𝓞 K)*((a:𝓞 K)+b*ξ+c*ξ^2))) :
    ∃ p : ℚ[X], f ∣ p^2-C ((d:ℚ)*k)*W := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨p,hp'⟩ := hf.surj (x * liftK t)
  refine ⟨p,?_⟩
  rw [hf.dvd,map_sub,map_pow,hp',map_mul,aeval_C,map_mul,map_intCast]
  have hv := congrArg (algebraMap (𝓞 K) K) ht
  rw [map_mul,map_mul,map_intCast] at hv
  change (d : K)*liftK _ = liftK t * liftK t at hv
  rw [lift_coord hx hp] at hv
  rw [mul_pow,sq (liftK t),←hv]
  linear_combination ((d:K)*algebraMap ℚ K k*aeval x W*(x*liftK ξ+1))*hx

end Level29
end

noncomputable section
namespace Level29
open Polynomial NumberField Module IntermediateField
open X29 (K ω)
open Level23 (N n_mul signed_norm E)

def delta : K := 2*(ω:K)-1

theorem delta_sq : delta^2 = 29 := by
  have h := congrArg (algebraMap (𝓞 K) K) X29.quad
  simp only [map_sub,map_pow,map_ofNat,map_zero] at h
  change (ω:K)^2-(ω:K)-7=0 at h
  unfold delta
  linear_combination 4*h

theorem norm_delta : Algebra.norm ℚ delta = -(29:ℚ)^3 := by
  let T := X^2-C (29:ℚ)
  have hm : T.Monic := monic_X_pow_sub_C _ (by decide)
  have hd : T.natDegree = 2 := by unfold T; rw [natDegree_X_pow_sub_C]
  have hi : Irreducible T := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b he
    have h : IsSquare (29:ℚ) := ⟨b,by rw [←he,sq]⟩
    norm_num at h
  have he : aeval delta T = 0 := by simp [T,delta_sq]
  have hy : IsIntegral ℚ delta := ⟨T,hm,he⟩
  have e : minpoly ℚ delta = T := (minpoly.eq_of_irreducible_of_monic hi he hm).symm
  have d : finrank ℚ⟮delta⟯ K = 3 := by
    have h := finrank_mul_finrank ℚ ℚ⟮delta⟯ K
    rw [adjoin.finrank hy,e,hd,X29.degree] at h
    omega
  have hgen := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hy)
  rw [adjoin.powerBasis_gen,adjoin.powerBasis_dim,minpoly_gen,e,hd] at hgen
  rw [Algebra.norm_eq_norm_adjoin ℚ delta,d,hgen]
  norm_num [T,coeff_X_pow]

theorem flip_poly : ∃ p : ℚ[X], F ∣ p^2-C 29 ∧ N F p = -(29:ℚ)^3 := by
  obtain ⟨p,hp⟩ := gen_ix.surj delta
  refine ⟨p,?_,?_⟩
  · rw [gen_ix.dvd,map_sub,map_pow,hp,aeval_C,map_ofNat,delta_sq,sub_self]
  · rw [←gen_ix.norm,hp,norm_delta]

theorem e29 : E 29 0 := by
  refine ⟨by norm_num,?_⟩
  rw [show (29:ℚ) = ((29:ℕ) : ℚ) by norm_num,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬2 ∣ 29)]
  rfl

variable {u g s : ℚ[X]} {d : ℚ}
theorem choose_square_root (hu : u.natDegree = 2) (hm : u.Monic)
    (hd : E d 0 ∨ E d 1) (hs : F ∣ s^2-C d*u) (hg : u ∣ g^2-F) :
    ∃ (D : ℚ) (t : ℚ[X]), (E D 0 ∨ E D 1) ∧ F ∣ t^2-C D*u ∧
      F.leadingCoeff * N F t = -D^3 * N u g := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (signed_norm deg_F6 hu hm hs hg) with h|h
  · obtain ⟨p,hp,hn⟩ := flip_poly
    have he : E (29*d) 0 ∨ E (29*d) 1 := by
      rcases hd with h|h
      · exact .inl (e29.mul h)
      · exact .inr (e29.mul h)
    refine ⟨29*d,p*s,he,?_,?_⟩
    · rw [map_mul,show (p*s)^2-C 29*C d*u =
        p^2*(s^2-C d*u)+(p^2-C 29)*(C d*u) by ring]
      exact dvd_add (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_left hp _)
    · rw [n_mul gen_ix.prime.ne_zero,hn]
      linear_combination -(29:ℚ)^3*h
  · exact ⟨d,s,hd,hs,by rw [h,neg_mul]⟩

end Level29
end

noncomputable section
namespace Level29
open Polynomial
open Level23 (interpolation prim_scale identity matching ratio Prim E)

variable {u g s : ℚ[X]} {d : ℚ}

theorem halving (hu : u.natDegree = 2) (hm : u.Monic) (hsq : Squarefree u) (hcg : IsCoprime u g)
    (hd0 : E d 0 ∨ E d 1) (hs : F ∣ s^2-C d*u) (hg : u ∣ g^2-F) :
    ∃ D : ℚ, (E D 0 ∨ E D 1) ∧ ∃ (l w : ℚ[X]) (t : ℚ), l.natDegree ≤ 3 ∧
      w.natDegree ≤ 2 ∧ Prim w ∧ t ≠ 0 ∧ l^2-C D*u*w^2 = C (t^2)*F ∧ u ∣ l-C t*g := by
  obtain ⟨d,r,hd',hr,hn⟩ := choose_square_root hu hm hd0 hs hg
  refine ⟨d,hd',?_⟩
  have hd : d ≠ 0 := hd'.elim E.ne E.ne
  obtain ⟨p,q,hp,hq,hq0,he⟩ := interpolation deg_F6 r
  obtain ⟨k,hk,hkw⟩ := prim_scale hq hq0
  let l := C k*p
  let w := C k*q
  have hl : l.natDegree ≤ 3 := (natDegree_C_mul_le k p).trans hp
  have hw : w.natDegree ≤ 2 := (natDegree_C_mul_le k q).trans hq
  have hw0 : w ≠ 0 := mul_ne_zero (C_ne_zero.mpr hk) hq0
  have hsl : F ∣ l-r*w := by
    rw [show l-r*w = C k*(p-r*q) by unfold l w; ring]
    exact dvd_mul_of_dvd_right he _
  obtain ⟨c,hc0,hc1⟩ := identity deg_F6 hu hsq hd hl hw hw0 hsl hr
  have nm := matching deg_F6 gen_ix.prime.irreducible.squarefree hu hm hl hw hd hc0 hc1 hsl hn
  have hv : u ∣ l^2-C c*g^2 := by
    rw [show l^2-C c*g^2 = u*(C d*w^2) - C c*(g^2-F) by linear_combination hc1]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hg _)
  obtain ⟨t,ht,ct⟩ := ratio hu hm hcg hv nm hc0
  exact ⟨l,w,t,hl,hw,hkw,fun h => hc0 (by rw [ct,h]; norm_num),ct ▸ hc1,ht⟩

theorem quad_deg (r δ : ℚ) : (U r δ).natDegree = 2 := by
  unfold U
  rw [natDegree_sub_C,natDegree_pow,natDegree_X_sub_C]

theorem quad_monic (r δ : ℚ) : (U r δ).Monic := by
  unfold U
  have h := (monic_X_sub_C r).pow 2
  rw [Monic,leadingCoeff_sub_of_degree_lt (degree_lt_degree
    (by rw [natDegree_C,natDegree_pow,natDegree_X_sub_C]; decide)),h.leadingCoeff]

theorem quad_sf (r δ : ℚ) (hd : δ ≠ 0) : Squarefree (U r δ) := by
  apply Polynomial.Separable.squarefree
  rw [separable_def]
  have he : C δ⁻¹*C δ = 1 := by rw [←map_mul,inv_mul_cancel₀ hd,map_one]
  have hh : C ((2:ℚ)⁻¹)*2 = 1 := by
    rw [← show C (2:ℚ) = 2 by rw [map_ofNat],←map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  refine ⟨-C δ⁻¹,C ((2:ℚ)⁻¹)*C δ⁻¹*(X-C r),?_⟩
  have der : derivative (U r δ) = 2*(X-C r) := by
    simp only [U,derivative_sub,derivative_pow,derivative_C,derivative_X,
      mul_one,sub_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,map_ofNat]
  rw [der,U]
  linear_combination he + C δ⁻¹*(X-C r)^2*hh

theorem half_special (r δ A B d : ℚ) (s : ℚ[X])
    (hδ : δ ≠ 0) (hd : E d 0 ∨ E d 1) (hs : F ∣ s^2-C d*U r δ) (hg : U r δ ∣ (R r A B)^2-F) :
    ∃ d : ℚ, (E d 0 ∨ E d 1) ∧ ∃ (l w : ℚ[X]) (t : ℚ), l.natDegree ≤ 3 ∧ w.natDegree ≤ 2 ∧ Prim w ∧
      t ≠ 0 ∧ l^2-C d*U r δ*w^2 = C (t^2)*F ∧ U r δ ∣ l-C t*R r A B := by
  have hc : IsCoprime (U r δ) (R r A B) := by
    obtain ⟨v,w,he⟩ := (coprime_F (quad_deg r δ)).symm
    obtain ⟨q,hq⟩ := hg
    refine ⟨v-w*q,w*R r A B,?_⟩
    linear_combination he + w*hq
  exact halving (quad_deg r δ) (quad_monic r δ)
    (quad_sf r δ hδ) hc hd hs hg
end Level29
end
