import Mathlib
import Conjectures.ArxivProblems.PowerCliqueSpectrum
import Conjectures.ArxivProblems.PaleySupportGap

/-!
# Bounding irreducible components of the support

First detect third-order contact on a lifted branch at a conjugate pair.
Then combine the resulting intersection estimate with residual weighted
evaluation on rectangles. We use the verified PaleyCurve and PaleyModes
results for intersections, balancing, ranks and moments.
-/

/-!
# First and second derivatives along a lifted branch

Basic multiplicity facts used in the bilinear contact argument.
-/

noncomputable section

namespace PaleyJoint.Contact

open Finset Polynomial Polynomial.Bivariate PaleyCurve

variable {K : Type*} [Field K] {p : ℕ}

lemma lower {n : ℕ} {F G : K[X]} (h : F ^ (n+1) ∣ G) : F^n ∣ G.derivative := by
  obtain ⟨a, rfl⟩ := h
  rw [derivative_mul, derivative_pow_succ]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _)

/-- Below the characteristic, vanishing of the derivative controls every
coefficient except the constant. -/
lemma raise [CharP K p] {F : K[X]} {s : K} {n : ℕ}
    (hn : n+1 < p) (h : (X-C s)^n ∣ F.derivative) (hz : F.eval s = 0) :
    (X-C s)^(n+1) ∣ F := by
  induction n with
  | zero => rwa [Nat.zero_add, pow_one, dvd_iff_isRoot, IsRoot.def]
  | succ n ih =>
    let L := X-C s
    obtain ⟨G,hG⟩ := ih (by omega) ((pow_dvd_pow L (Nat.le_succ _)).trans h)
    rw [hG,derivative_mul,derivative_pow_succ] at h
    have hd : L ∣ G := by
      have ha := (dvd_add_left (dvd_mul_right _ _)).mp h
      change L^(n+1) ∣ _ at ha
      rw [show L = X - C s from rfl, pow_succ, derivative_sub, derivative_X,
        derivative_C, sub_zero, mul_one, mul_comm _ ((X-C s)^n), mul_assoc] at ha
      have hb := (mul_dvd_mul_iff_left (pow_ne_zero n (X_sub_C_ne_zero s))).mp ha
      rw [dvd_iff_isRoot, IsRoot.def, eval_mul, eval_C, ← Nat.cast_succ, mul_eq_zero] at hb
      rw [show L = X - C s from rfl, dvd_iff_isRoot, IsRoot.def]
      apply hb.resolve_left
      rw [CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [hG,pow_succ _ (n+1)]
    exact mul_dvd_mul_left _ hd

lemma copr {s : K} {H : K[X]} (hH : H.eval s ≠ 0) (n : ℕ) :
    IsCoprime ((X-C s)^n) H := by
  apply IsCoprime.pow_left
  rw [(irreducible_X_sub_C s).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def]
  exact hH

/-- Uniqueness to finite order for a homogeneous linear differential equation
of order one at an ordinary point. -/
lemma ordinary [CharP K p] {n : ℕ} {H F B : K[X]} {s : K}
    (hp : n+1 < p) (hH : H.eval s ≠ 0) (hF : F.eval s = 0)
    (ha : (X-C s)^n ∣ H*F.derivative - B*F) :
    (X-C s)^(n+1) ∣ F := by
  induction n with
  | zero => rwa [Nat.zero_add,pow_one,dvd_iff_isRoot,IsRoot.def]
  | succ n ih =>
    have hf := ih (by omega) ((pow_dvd_pow _ (Nat.le_succ _)).trans ha)
    apply raise hp _ hF
    apply (copr hH _).dvd_of_dvd_mul_left
    exact (dvd_sub_left (dvd_mul_of_dvd_right hf B)).mp ha

/-- A reciprocal with zero second derivative through order n−1 is linear
through order n+1. The conclusion is cleared of denominators. -/
lemma reciprocal [CharP K p] {n : ℕ} {H : K[X]} {s : K}
    (hp : n+2 < p) (hH : H.eval s ≠ 0)
    (hd : (X-C s)^n ∣ H*H.derivative.derivative - 2*H.derivative^2) :
    ∃ (Z : K[X]) (c : K), c ≠ 0 ∧ Z.natDegree ≤ 1 ∧
      (X-C s)^(n+2) ∣ Z*H - C c := by
  let Z := C (H.eval s) - C (H.derivative.eval s)*(X-C s)
  have dz : Z.derivative = -C (H.derivative.eval s) := by simp [Z]
  have ez : Z.eval s = H.eval s := by simp [Z]
  refine ⟨Z, H.eval s ^ 2, pow_ne_zero _ hH, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simp)))
  apply raise hp
  · refine ordinary (by omega) hH (B := 2*H.derivative) ?_ ?_
    · simp only [derivative_sub,derivative_mul,derivative_C,dz,eval_sub,
        eval_add,eval_mul,eval_neg,eval_C,ez,eval_zero]
      ring
    · simp only [derivative_sub,derivative_mul,derivative_C,dz,
        derivative_add,derivative_neg,derivative_zero]
      convert dvd_mul_of_dvd_right hd Z using 1
      ring
  · rw [eval_sub,eval_mul,eval_C,ez,pow_two,sub_self]


def dx (f : K[X][Y]) : K[X][Y] := swap ((swap f).derivative)

lemma chain (f : K[X][Y]) (q : K[X]) :
    (f.eval q).derivative = (dx f).eval q + f.derivative.eval q * q.derivative := by
  have step (F G : K[X][Y]) (hF : (F.eval q).derivative =
          (dx F).eval q + F.derivative.eval q * q.derivative)
      (hG : (G.eval q).derivative = (dx G).eval q + G.derivative.eval q * q.derivative) :
      ((F * G).eval q).derivative =
          (dx (F * G)).eval q + (F * G).derivative.eval q * q.derivative := by
    rw [eval_mul,derivative_mul,hF,hG]
    simp only [dx,map_mul,derivative_mul,map_add,swap_swap_apply,eval_add,eval_mul]
    ring
  induction f using Polynomial.induction_on with
  | C a =>
    have h : dx (C a) = C a.derivative := by
      rw [dx,swap_C,derivative_map,← swap_C,swap_swap_apply]
    rw [h,eval_C,eval_C,derivative_C,eval_zero,zero_mul,add_zero]
  | add a b ha hb =>
    rw [eval_add,derivative_add,ha,hb]
    simp only [dx,map_add,eval_add]
    ring
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    apply step _ _ ih
    simp [dx,swap_Y]


end PaleyJoint.Contact
end

/-!
# Contact at conjugate pairs

The two Frobenius differences vanish at every marked point. Along a smooth
branch their linear approximations leave a third order zero.
-/

noncomputable section

namespace PaleyJoint.Contact

open Finset Polynomial Polynomial.Bivariate PaleyCurve

variable {K : Type*} [Field K] {p : ℕ}

def curvature (G : K[X][Y]) : K[X][Y] :=
  G.derivative^2 * dx (dx G) -
    dx G * G.derivative * ((dx G).derivative + dx G.derivative) +
    dx G^2 * G.derivative.derivative

def test (p : ℕ) (G : K[X][Y]) : K[X][Y] :=
  let A := dx G
  let B := G.derivative
  let U := X^p - C X
  let V := C X^p - X
  2*A*B*(A*U+B*V) - curvature G * U * V

lemma second {n : ℕ} {L q : K[X]} {G : K[X][Y]}
    (h : L^(n+2) ∣ G.eval q) :
    L^n ∣ (curvature G).eval q + (G.derivative.eval q)^3*q.derivative.derivative := by
  let A := (dx G).eval q
  let B := G.derivative.eval q
  let D := (dx G).derivative.eval q + (dx G.derivative).eval q
  let J := G.derivative.derivative.eval q
  have h₁ := lower h
  have h₂ := lower h₁
  have h₀ := (pow_dvd_pow L (Nat.le_succ _)).trans h₁
  convert dvd_add (dvd_mul_of_dvd_right h₂ (B^2))
      (dvd_mul_of_dvd_left h₀ (-B*D+(A-B*q.derivative)*J)) using 1
  simp only [curvature,A,B,D,J,chain,derivative_add,derivative_mul,eval_mul,
    eval_add,eval_sub,eval_pow]
  ring

private lemma compare_args {L A B U V Q H : K[X]} {m : ℕ}
    (hx : L^m ∣ U+L) (hy : L^m ∣ V+L*H) :
    L^m ∣ 2*A*B*(A*U+B*V)-Q*U*V - (-2*A*B*(A+B*H)*L-Q*L^2*H) := by
  convert dvd_add (dvd_mul_of_dvd_left hx (2*A^2*B-Q*V))
    (dvd_mul_of_dvd_left hy (2*A*B^2+Q*L)) using 1
  ring

private lemma compare_gradient {L A B Q H t u : K[X]} {n : ℕ}
    (ha : L^(n+2) ∣ A+B*t) (hb : L^(n+1) ∣ Q+B^3*u) :
    L^(n+3) ∣ -2*A*B*(A+B*H)*L-Q*L^2*H - B^3*(2*t*(H-t)*L+L^2*H*u) := by
  have ha' : L^(n+3) ∣ (A+B*t)*L := by
    rw [pow_succ _ (n+2)]
    exact mul_dvd_mul_right ha _
  have hb' : L^(n+3) ∣ (Q+B^3*u)*L^2 := by
    rw [show n+3 = n+1+2 by omega,pow_add]
    exact mul_dvd_mul_right hb _
  convert dvd_sub (dvd_mul_of_dvd_left ha' (-2*B*(A-B*t+B*H)))
    (dvd_mul_of_dvd_left hb' H) using 1
  ring

lemma specialize (G : K[X][Y]) (q : K[X]) (s : K) :
    (G.eval q).eval s = G.evalEval s (q.eval s) := by
  rw [← map_evalRingHom_eval, eval_map]
  exact (eval₂_hom (p := G) (evalRingHom s) q).symm

variable [Fact p.Prime] [CharP K p]

lemma approximation {n : ℕ} {s : K} (hs : (s^p)^p = s) (hn : n+3 ≤ p)
    (H : K[X]) (G : K[X][Y]) (q : K[X])
    (hq : q = C (s^p) + (X-C s)*H)
    (hg : (X-C s)^(n+3) ∣ G.eval q) :
    (X-C s)^(n+3) ∣ (test p G).eval q -
      (G.derivative.eval q)^3*(X-C s)^3*(H*H.derivative.derivative-2*H.derivative^2) := by
  let L := X-C s
  have hu : L^(n+3) ∣ q^p-X+L := by
    rw [hq,add_pow_char _ _ p,← map_pow,hs,mul_pow]
    convert dvd_mul_of_dvd_left (pow_dvd_pow L hn) (H^p) using 1
    dsimp [L]
    ring
  have hv : L^(n+3) ∣ X^p-q+L*H := by
    rw [hq,show X^p - (C (s^p)+(X-C s)*H)+L*H = X^p-C (s^p) by dsimp [L]; ring]
    rw [map_pow,← sub_pow_char]
    exact pow_dvd_pow L hn
  have ha := lower hg
  rw [chain] at ha
  have hb := second (n := n+1) hg
  simp only [test,eval_sub,eval_mul,eval_add,eval_X,eval_C,eval_pow,eval_ofNat]
  have he := dvd_add (compare_args (A := (dx G).eval q) (B := G.derivative.eval q)
      (Q := (curvature G).eval q) hu hv) (compare_gradient ha hb (H := H))
  rw [sub_add_sub_cancel] at he
  convert he using 1
  have ht : q.derivative = H+L*H.derivative := by
    rw [hq,derivative_add,derivative_C]; simp [L]
  rw [ht]
  simp only [L,derivative_add,derivative_mul,derivative_sub,derivative_C,derivative_X]
  ring


/-- One smooth lift, used with the same parameter in both equations. -/
lemma branch {n : ℕ} {G : K[X][Y]} {s : K}
    (hs : (s^p)^p = s) (hn : n+3 ≤ p)
    (hz : G.evalEval s (s^p) = 0) (hd : G.derivative.evalEval s (s^p) ≠ 0) :
    ∃ q H : K[X], q = C (s^p)+(X-C s)*H ∧ (X-C s)^(n+3) ∣ G.eval q ∧
      (X-C s)^(n+3) ∣ (test p G).eval q -
        (G.derivative.eval q)^3*(X-C s)^3*(H*H.derivative.derivative-2*H.derivative^2) := by
  obtain ⟨q,hq,hg⟩ := lift_branch hz hd (n+3)
  obtain ⟨H,hH⟩ : X-C s ∣ q-C (s^p) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub,eval_C,hq,sub_self]
  have h : q = C (s^p)+(X-C s)*H := by rw [← hH]; ring
  exact ⟨q,H,h,hg,approximation hs hn H G q h hg⟩

lemma flat {n : ℕ} {G : K[X][Y]} {s : K}
    (hs : (s^p)^p = s) (hn : n+3 ≤ p)
    (hz : G.evalEval s (s^p) = 0) (hd : G.derivative.evalEval s (s^p) ≠ 0)
    (ha : (dx G).evalEval s (s^p) ≠ 0) (hw : G ∣ test p G) :
    ∃ (q Z : K[X]) (c : K), c ≠ 0 ∧ Z.natDegree ≤ 1 ∧
      (X-C s)^(n+3) ∣ G.eval q ∧ (X-C s)^(n+3) ∣ (q-C (s^p))*Z-(X-C s)*C c := by
  obtain ⟨q,H,hq,hg,hw'⟩ := branch hs hn hz hd
  have he : q.eval s = s^p := by simp [hq]
  have hB : (G.derivative.eval q).eval s ≠ 0 := by rw [specialize,he]; exact hd
  have hH : H.eval s ≠ 0 := by
    have h₁ := (dvd_pow_self (X-C s) (show n+2 ≠ 0 by omega)).trans (lower hg)
    rw [chain,dvd_iff_isRoot,IsRoot.def,eval_add,eval_mul,specialize,he] at h₁
    have h₂ : q.derivative.eval s = H.eval s := by rw [hq,derivative_add,derivative_C]; simp
    intro h
    rw [h₂,h,mul_zero,add_zero] at h₁
    exact ha h₁
  have hdv : (X-C s)^(n+3) ∣ (test p G).eval q := by
    obtain ⟨R,hR⟩ := hw
    rw [hR,eval_mul]
    exact dvd_mul_of_dvd_left hg _
  have h₀ := (dvd_sub_right hdv).mp hw'
  rw [mul_assoc] at h₀
  have h₁ := ((copr hB _).pow_right).dvd_of_dvd_mul_left h₀
  rw [pow_add,mul_comm _ ((X-C s)^3)] at h₁
  have h₂ := (mul_dvd_mul_iff_left (pow_ne_zero 3 (X_sub_C_ne_zero s))).mp h₁
  obtain ⟨Z,c,hc,hZ,ht⟩ := reciprocal (p := p) (by omega) hH h₂
  refine ⟨q,Z,c,hc,hZ,hg,?_⟩
  rw [pow_succ' _ (n+2),hq]
  convert mul_dvd_mul_left (X-C s) ht using 1
  ring


end PaleyJoint.Contact
end

/-!
# The bilinear contact bound

Bounding the degrees with one unit of slack avoids case distinctions for
vanishing derivatives. The final bound is uniform in the component.
-/

noncomputable section

namespace PaleyJoint.Contact

open Finset Polynomial Polynomial.Bivariate PaleyCurve

variable {K : Type*} [Field K] {p : ℕ}

/- This simultaneous-lift version adapts the resultant argument of
PaleyCurve.divides_of_contact from the approved clique-gap proof. -/
lemma common {f g : K[X][Y]} (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    {s : Finset K} {m : ℕ}
    (hb : ∀ i ∈ s, ∃ q : K[X], (X - C i)^m ∣ f.eval q ∧ (X - C i)^m ∣ g.eval q)
    (hn : f.natDegree * xdeg g + g.natDegree * xdeg f < s.card * m) : f ∣ g := by
  classical
  have hp := hf.isPrimitive hd
  have hz : resultant f g = 0 := by
    obtain ⟨u, v, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f g
      (le_refl f.natDegree) (le_refl g.natDegree) (Or.inl hd)
    have hdiv : (∏ i ∈ s, (X - C i) ^ m) ∣ resultant f g := by
      apply Finset.prod_dvd_of_coprime
        (fun i _ j _ h => (pairwise_coprime_X_sub_C (Function.injective_id (α := K)) h).pow)
      intro i hi
      obtain ⟨q, hdq, hq⟩ := hb i hi
      have he' := congrArg (eval q) he
      simp only [eval_add, eval_mul, eval_C] at he'
      rw [← he']
      exact dvd_add (dvd_mul_of_dvd_left hdq _) (dvd_mul_of_dvd_left hq _)
    by_contra h
    have ht := (natDegree_le_of_dvd hdiv h).trans (elimination_bound f g)
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C i).pow m)] at ht
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at ht
    exact hn.not_ge ht
  let ρ := algebraMap K[X] (FractionRing K[X])
  have hinj := IsFractionRing.injective K[X] (FractionRing K[X])
  have hzero : resultant (f.map ρ) (g.map ρ) = 0 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map, hz, map_zero]
  have hfi : Irreducible (f.map ρ) := hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  apply hp.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing K[X])
  by_contra h
  exact (resultant_eq_zero_iff.mp hzero).2 (hfi.coprime_iff_not_dvd.mpr h)

lemma dx_deg {G : K[X][Y]} (h : xdeg G ≠ 0) : xdeg (dx G) < xdeg G := by
  rw [xdeg,dx,swap_swap_apply]
  exact natDegree_derivative_lt h

lemma dx_other (G : K[X][Y]) : (dx G).natDegree ≤ G.natDegree := by
  have h := xdeg_derivative_le (swap G)
  rwa [xdeg,xdeg,swap_swap_apply] at h

lemma grow {i j : ℕ} (h : i ≤ j) {F : K[X][Y]} (hF : F ∈ box K i) :
    F ∈ box K j :=
  ⟨hF.1.trans h,hF.2.trans h⟩

lemma dyBox {i : ℕ} {F : K[X][Y]} (hF : F ∈ box K i) :
    F.derivative ∈ box K i :=
  ⟨(xdeg_derivative_le F).trans hF.1,(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.2)⟩

lemma swapBox {i : ℕ} {F : K[X][Y]} (hF : F ∈ box K i) : swap F ∈ box K i :=
  ⟨by rw [xdeg,swap_swap_apply]; exact hF.2,hF.1⟩

lemma dxBox {i : ℕ} {F : K[X][Y]} (hF : F ∈ box K i) : dx F ∈ box K i :=
  swapBox (dyBox (swapBox hF))

lemma two_mem : (2 : K[X][Y]) ∈ box K 0 := by simp [mem_box,xdeg,map_ofNat]

lemma size {b : ℕ} {F : K[X][Y]} (hF : F ∈ box K b) (hp : 1 ≤ p) :
    test p F ∈ box K (p+1+3*b) := by
  have hX : (X : K[X][Y]) ∈ box K 1 := by simp [mem_box,xdeg,swap_Y]
  have hC : C (X : K[X]) ∈ box K 1 := by simp [mem_box,xdeg,swap_X]
  have hU := (box K p).sub_mem (grow (show p*1 ≤ p by omega) (pow_mem_box hX p)) (grow hp hC)
  have hV := (box K p).sub_mem (grow (show p*1 ≤ p by omega) (pow_mem_box hC p)) (grow hp hX)
  have hP : (X^p - C X)*(C X^p - X) ∈ box K (p+1) := by
    rw [mem_box,xdeg,map_mul,map_sub,map_sub,map_pow,map_pow,swap_X,swap_Y]
    constructor <;> apply natDegree_mul_le.trans
    · conv_rhs => rw [add_comm]
      apply Nat.add_le_add
      · exact (natDegree_sub_le _ _).trans (by simp)
      exact (natDegree_sub_le _ _).trans (by simp)
    apply Nat.add_le_add
    · exact (natDegree_sub_le _ _).trans (by simp)
    exact (natDegree_sub_le _ _).trans (by simp)
  have hA := dxBox hF
  have hB := dyBox hF
  have hQ : curvature F ∈ box K (3*b) := by
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · exact grow (by omega) (mul_mem_box (pow_mem_box hB 2) (dxBox hA))
      exact grow (by omega) (mul_mem_box (mul_mem_box hA hB)
        ((box K b).add_mem (dyBox hA) (dxBox hB)))
    exact grow (by omega) (mul_mem_box (pow_mem_box hA 2) (dyBox hB))
  unfold test
  dsimp only
  apply Submodule.sub_mem
  · exact grow (by omega) (mul_mem_box (mul_mem_box (mul_mem_box two_mem hA) hB)
      ((box K (b+p)).add_mem (mul_mem_box hA hU) (mul_mem_box hB hV)))
  rw [mul_assoc]
  exact grow (by omega) (mul_mem_box hQ hP)

def osculant (s t : K) (Z : K[X]) (c : K) : K[X][Y] :=
  (X - C (C t)) * C Z - C (X - C s) * C (C c)

lemma osculant_ne {c : K} (hc : c ≠ 0) (s t : K) (Z : K[X]) :
    osculant s t Z c ≠ 0 := by
  intro h
  have hv := congrArg (eval (C t)) h
  simp [osculant,X_sub_C_ne_zero,hc] at hv

lemma osculant_small {Z : K[X]} (hz : Z.natDegree ≤ 1) (s t c : K) :
    osculant s t Z c ∈ box K 1 := by
  rw [mem_box,osculant,xdeg,map_sub,map_mul,map_mul,map_sub,
    swap_Y,swap_C_C,swap_C,map_sub C (X : K[X]) (C s),
    map_sub swap (C X : K[X][Y]) (C (C s)),swap_X,swap_C_C,swap_C_C]
  constructor <;> apply (natDegree_sub_le _ _).trans <;> apply max_le <;>
      apply natDegree_mul_le.trans
  · simpa using (natDegree_map_le (p := Z) (f := C)).trans hz
  · simp
  · simp
  · simp

variable [Fact p.Prime] [CharP K p]

lemma not_flat {b : ℕ} {G : K[X][Y]} {s : K}
    (hs : (s^p)^p = s) (hp : 2*b+1 ≤ p) (hb : 2 ≤ b)
    (hi : Irreducible G) (hx : xdeg G = b) (hy : G.natDegree = b)
    (hz : G.evalEval s (s^p) = 0) (hd : G.derivative.evalEval s (s^p) ≠ 0)
    (ha : (dx G).evalEval s (s^p) ≠ 0) : ¬G ∣ test p G := by
  intro hw
  let n := 2*b-2
  have hn : n+3 = 2*b+1 := by dsimp [n]; omega
  obtain ⟨q,Z,c,hc,hZ,hg,he⟩ := flat hs (le_trans hn.le hp) hz hd ha hw
  have ht := osculant_small hZ s (s^p) c
  have hm : G ∣ osculant s (s^p) Z c := by
    refine common hi (by omega) (s := {s}) (m := n+3) ?_ ?_
    · intro i hi'
      rw [mem_singleton.mp hi']
      exact ⟨q,hg,by simpa only [osculant,eval_sub,eval_mul,eval_C,eval_X] using he⟩
    rw [card_singleton, one_mul, hx, hy, hn]
    have h := Nat.mul_le_mul_left b ht.1
    have k := Nat.mul_le_mul_right b ht.2
    omega
  have := natDegree_le_of_dvd hm (osculant_ne hc _ _ _)
  exact (by omega : ¬G.natDegree ≤ 1) (this.trans ht.2)


omit [Fact p.Prime] [CharP K p] in
lemma count {b : ℕ} {G : K[X][Y]} {S : Finset K}
    (hi : Irreducible G) (hx : xdeg G = b) (hy : G.natDegree = b)
    (hb : b ≠ 0) (hz : ∀ s ∈ S, G.evalEval s (s^p) = 0)
    {D : K[X][Y]} (hd : D ∈ box K b) (h : ¬G ∣ D) :
    (by classical exact (S.filter fun s => D.evalEval s (s^p) = 0).card : ℕ) ≤ 2*b^2 := by
  classical
  by_contra! hn
  apply h
  refine divides_of_many hi (hy ▸ hb) (s := S.filter fun s => D.evalEval s (s^p) = 0)
    (y := fun s => s^p) Function.injective_id.injOn
    (fun s hs => hz s (mem_filter.mp hs).1) (fun s hs => (mem_filter.mp hs).2) ?_
  rw [hx,hy]
  apply lt_of_le_of_lt _ hn
  nlinarith [Nat.mul_le_mul_left b hd.1,Nat.mul_le_mul_right b hd.2]

/-- A smooth marked branch has contact at least three. Contact everywhere
as a component would instead force a bilinear osculant to order 2b+1 at
one ordinary mark. -/
theorem bound {b : ℕ} {G : K[X][Y]} {S : Finset K}
    (hs : ∀ s : K, (s^p)^p = s) (hp : 2*b+1 ≤ p) (hb : 2 ≤ b)
    (hi : Irreducible G) (hx : xdeg G = b) (hy : G.natDegree = b)
    (hz : ∀ s ∈ S, G.evalEval s (s^p) = 0) :
    3*S.card ≤ 2*b*(p+1)+12*b^2 := by
  classical
  have hg : G ∈ box K b := ⟨hx.le,hy.le⟩
  have hn : b ≠ 0 := by omega
  have hA : ¬G ∣ dx G := by
    intro he
    have h := derivative_ne_of_small (p := p) (swap.injective.ne hi.ne_zero)
      (F := swap G) (by change xdeg G ≠ 0; omega) (by change xdeg G < p; omega)
    have h' : swap G ∣ (swap G).derivative := by
      simpa only [dx,swap_swap_apply] using map_dvd swap he
    exact (dx_deg (G := G) (by omega)).not_ge
      (by rw [xdeg,xdeg,dx,swap_swap_apply]; exact natDegree_le_of_dvd h' h)
  have hB : ¬G ∣ G.derivative := by
    intro he
    have h := derivative_ne_of_small (p := p) hi.ne_zero (by omega) (by omega)
    exact (natDegree_derivative_lt (by omega : G.natDegree ≠ 0)).not_ge
      (natDegree_le_of_dvd he h)
  let U := S.filter fun s => (dx G).evalEval s (s^p) = 0
  let V := S.filter fun s => G.derivative.evalEval s (s^p) = 0
  have hu : U.card ≤ 2*b^2 := count hi hx hy hn hz (dxBox hg) hA
  have hv : V.card ≤ 2*b^2 := count hi hx hy hn hz (dyBox hg) hB
  by_contra! hm
  have he := card_union_le U V
  obtain ⟨s,hs'⟩ := exists_mem_notMem_of_card_lt_card
    (show (U ∪ V).card < S.card by nlinarith)
  have h₀ := hz s hs'.1
  have h₁ : G.derivative.evalEval s (s^p) ≠ 0 := fun h =>
    hs'.2 (mem_union_right U (mem_filter.mpr ⟨hs'.1,h⟩))
  have h₂ : (dx G).evalEval s (s^p) ≠ 0 := fun h =>
    hs'.2 (mem_union_left V (mem_filter.mpr ⟨hs'.1,h⟩))
  apply not_flat (hs s) hp hb hi hx hy h₀ h₁ h₂
  refine common hi (by omega) (s := S \ V) (m := 3) ?_ ?_
  · intro t ht
    obtain ⟨ht₀,ht₁⟩ := mem_sdiff.mp ht
    have h : G.derivative.evalEval t (t^p) ≠ 0 := fun h =>
      ht₁ (mem_filter.mpr ⟨ht₀,h⟩)
    obtain ⟨q,H,_,hq,hc⟩ := branch (hs t) (n := 0) (by omega) (hz t ht₀) h
    exact ⟨q,hq,(dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mp hc⟩
  rw [hx,hy,card_sdiff_of_subset (show V ⊆ S from filter_subset _ _)]
  have h := size hg (show 1 ≤ p by omega)
  nlinarith [Nat.mul_le_mul_left b h.1,Nat.mul_le_mul_right b h.2,
    show S.card ≤ S.card - V.card + V.card by omega]


end PaleyJoint.Contact
end

/-!
# Residual evaluation

The rectangular monomials in the approved minimum-support proof annihilate
every low-degree polynomial. For a residual word this gives an upper bound
on the evaluation rank by the nondegenerate diagonal pairing.
-/

noncomputable section

namespace PaleyJoint.Grid

open Finset Polynomial Polynomial.Bivariate PaleyCurve PaleyModes Module

variable {K : Type*} [Field K] [Fintype K] {p r d j : ℕ}
    {w : K → K} {F G : K[X][Y]}

def atMark (p : ℕ) (F : K[X][Y]) (x : K) := F.evalEval x (x^p)

omit [Fintype K] in
lemma at_mul (F G : K[X][Y]) (x : K) :
    atMark p (F*G) x = atMark p F x * atMark p G x :=
  evalEval_mul _ _ _ _

def cost (F : K[X][Y]) := xdeg F + F.natDegree

omit [Fintype K] in
lemma cost_mul (hf : F ≠ 0) (hg : G ≠ 0) : cost (F*G) = cost F + cost G := by
  simp only [cost,xdeg,map_mul,natDegree_mul hf hg,
    natDegree_mul (swap.injective.ne hf) (swap.injective.ne hg)]
  omega

/-- Weighted evaluation in the square of side r+1. -/
def Orth (p r : ℕ) (w : K → K) :=
  ∀ F ∈ box K r, ∑ z, w z * atMark p F z = 0

lemma expansion (h : Rect.Relation p r w) : Orth p r w := by
  intro F hF
  have he (z : K) :
      atMark p F z = ∑ j ∈ range (r+1), ∑ i ∈ range (r+1),
        (F.coeff j).coeff i * (z^i * (z^p)^j) := by
    rw [atMark,← map_evalRingHom_eval,
      eval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_of_le hF.2))]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_map,coe_evalRingHom,
      eval_eq_sum_range' (((coeff_bound F j).trans hF.1).trans_lt (Nat.lt_succ_self _)),
      Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he,Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  convert congrArg ((F.coeff j).coeff i * ·)
    (h i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj))) using 1
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp

lemma Orth.trim {m : ℕ} (h : Orth p m w) (G : K[X][Y]) (hr : cost G + r ≤ m) :
    Orth p r (fun z => w z * atMark p G z) := by
  intro U hU
  have hG : G ∈ box K (cost G) := ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩
  simpa only [at_mul,mul_assoc] using h (G*U) (Contact.grow hr (mul_mem_box hG hU))

abbrev ev (p : ℕ) (S : Finset K) :=
  Signed.boxEval (fun z : S => z.val) (fun z => z.val^p)

def Van (p : ℕ) (S : Finset K) (F : K[X][Y]) :=
  ∀ z ∈ S, atMark p F z = 0

omit [Fintype K] in
lemma inject {S : Finset K}
    (h : ∀ P ∈ Signed.box K d j, Van p S P → P = 0) :
    Function.Injective (ev p S d j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P hP
  exact Subtype.ext (h P P.property fun z hz => congrFun hP ⟨z,hz⟩)

lemma rank (hw : Orth p r w) (hr : 2*(j+d) ≤ r) :
    2 * finrank K (LinearMap.range (ev p (marks w) d j)) ≤ (marks w).card := by
  classical
  let φ : Module.Dual K (↥(marks w) → K) :=
    { toFun := fun f => ∑ z : marks w, w z * f z
      map_add' := by intro x y; simp [mul_add,sum_add_distrib]
      map_smul' := by intro c u; simp [Finset.mul_sum,mul_left_comm] }
  rw [two_mul,← Fintype.card_coe]
  apply Rect.pair_bound φ
  · intro t
    change ∑ u : marks w, w u * (Pi.single t (1:K) : ↥(marks w) → K) u ≠ 0
    simpa [Pi.single_apply] using (marked _ _).mp t.property
  · rintro _ ⟨U,rfl⟩ _ ⟨V,rfl⟩
    have h := Signed.mul_mem_box U.property V.property
    have h₀ : U.val*V.val ∈ box K r := by
      rw [Signed.mem_box] at h
      exact ⟨by omega,by omega⟩
    have he := (Rect.on_support w (atMark p (U.val*V.val))).trans (hw _ h₀)
    simp only [at_mul] at he
    exact he

lemma full (hw : Orth p r w) (hr : 2*(j+d) ≤ r)
    (h : ∀ P ∈ Signed.box K d j, Van p (marks w) P → P = 0) :
    2*((j+d+1)*(j+1)) ≤ (marks w).card := by
  have ht := rank hw hr
  rwa [LinearMap.finrank_range_of_inj (inject h),Signed.finrank_box] at ht

omit [Fintype K] in
lemma polynomial {S : Finset K} (p : ℕ) (h : S.card < (j+1)^2) :
    ∃ P : K[X][Y], P ≠ 0 ∧ Van p S P ∧ cost P ≤ 2*j := by
  by_contra! hn
  have he : Function.Injective (ev p S 0 j) := by
    apply inject
    intro P hP hv
    by_contra hp
    have := hn P hp hv
    rw [Signed.mem_box] at hP
    unfold cost at this
    omega
  have hb := LinearMap.finrank_le_finrank_of_injective he
  rw [Signed.finrank_box,finrank_pi,Fintype.card_coe,Nat.add_zero] at hb
  rw [pow_two] at h
  omega

omit [Fintype K] in
lemma minimal {S : Finset K} (p : ℕ) (h : S.card < (j+1)^2) :
    ∃ P : K[X][Y], P ≠ 0 ∧ Van p S P ∧ cost P ≤ 2*j ∧
      ∀ Q, Q ≠ 0 → Van p S Q → cost P ≤ cost Q := by
  classical
  let R (n : ℕ) := ∃ Q : K[X][Y], Q ≠ 0 ∧ Van p S Q ∧ cost Q = n
  obtain ⟨U,hu,he,hd⟩ := polynomial p h
  have hr : ∃ n, R n := ⟨cost U,U,hu,he,rfl⟩
  obtain ⟨P,hp,hv,h₀⟩ := Nat.find_spec hr
  refine ⟨P,hp,hv,h₀.trans_le ((Nat.find_min' hr ⟨U,hu,he,rfl⟩).trans hd),?_⟩
  exact fun Q hq hq' => h₀.trans_le (Nat.find_min' hr ⟨Q,hq,hq',rfl⟩)


end PaleyJoint.Grid
end

/-!
# An irreducible component through any prescribed mark

Minimize the sum of the separate degrees first. Even if the prescribed
mark is at a crossing, the factor through it carries an independent
residual relation of high order.
-/

noncomputable section

namespace PaleyJoint.Grid

open Finset Polynomial Polynomial.Bivariate PaleyCurve PaleyModes Module

variable {K : Type*} [Field K] [Fintype K] {p r d j : ℕ}
    {w : K → K} {F G : K[X][Y]}

omit [Fintype K] in
lemma choose_factor {x : K} (hf : F ≠ 0) (h : atMark p F x = 0) :
    ∃ G, Irreducible G ∧ G ∣ F ∧ atMark p G x = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact False.elim (hf rfl)
  | unit F hu =>
    obtain ⟨H,hH⟩ : F ∣ 1 := hu.dvd
    have he := congrArg (fun P => atMark p P x) hH
    rw [at_mul,h,zero_mul,atMark,evalEval_one] at he
    exact False.elim (one_ne_zero he)
  | mul F G hf' hi ih =>
    rw [at_mul,mul_eq_zero] at h
    rcases h with h|h
    · exact ⟨G,hi,dvd_mul_right _ _,h⟩
    obtain ⟨H,hH,h₁,h₂⟩ := ih hf' h
    exact ⟨H,hH,dvd_mul_of_dvd_right h₁ _,h₂⟩

/-- The complementary factor keeps all moment equations in a smaller box.
Only the total cost matters for the minimality conclusion. -/
structure Residual (p r : ℕ) (G : K[X][Y]) (w : K → K) : Prop where
  irr : Irreducible G
  van : Van p (marks w) G
  orth : Orth p r w
  least : ∀ U, U ≠ 0 → Van p (marks w) U → cost G ≤ cost U

lemma residual {x : K} (h : x ∈ marks w) {m a : ℕ} (hw : Orth p m w)
    (hb : (marks w).card < (a+1)^2) (hr : 2*a+r ≤ m) :
    ∃ (G : K[X][Y]) (v : K → K), Residual p r G v ∧ atMark p G x = 0 ∧
      cost G ≤ 2*a ∧ marks v ⊆ marks w := by
  obtain ⟨P,hp,hv,hb',hl⟩ := minimal p hb
  obtain ⟨G,hi,⟨U,hu⟩,hx⟩ := choose_factor hp (hv x h)
  have hu' : U ≠ 0 := fun e => hp (by rw [hu,e,mul_zero])
  have he : cost P = cost G+cost U := by rw [hu,cost_mul hi.ne_zero hu']
  let v := fun z => w z * atMark p U z
  have hm (z : K) : z ∈ marks v ↔ z ∈ marks w ∧ atMark p U z ≠ 0 := by
    simp [v]
  refine ⟨G,v,⟨hi,?_,hw.trim U (by omega),?_⟩,hx,by omega,fun z hz => ((hm z).mp hz).1⟩
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := (hm z).mp hz
    have hh := hv z hz₁
    rw [hu,at_mul,mul_eq_zero] at hh
    exact hh.resolve_right hz₂
  · intro Q hq hh
    have h₀ : Van p (marks w) (Q*U) := by
      intro z hz
      rw [at_mul,mul_eq_zero]
      by_cases hz' : atMark p U z = 0
      · exact Or.inr hz'
      exact Or.inl (hh z ((hm z).mpr ⟨hz,hz'⟩))
    have := hl _ (mul_ne_zero hq hu') h₀
    rw [cost_mul hq hu'] at this
    omega

namespace Residual

variable (H : Residual p r G w)
include H

lemma positive {x : K} (hx : atMark p G x = 0) : 0 < cost G := by
  by_contra! h
  have h₀ := eq_C_of_natDegree_eq_zero (show G.natDegree = 0 by unfold cost at h; omega)
  have h₁ := eq_C_of_natDegree_eq_zero
    (show (G.coeff 0).natDegree = 0 by have := coeff_bound G 0; unfold cost at h; omega)
  rw [atMark,h₀,evalEval_C,h₁,eval_C] at hx
  exact H.irr.ne_zero (by rw [h₀,h₁,hx,map_zero,map_zero])

lemma initial (hc : 0 < cost G) (hr : 2*cost G ≤ r) :
    cost G < (marks w).card ∧ cost G * (cost G / 2) < (marks w).card := by
  let b := cost G/2
  let j := cost G-1-b
  let d := b-j
  have hy : j+d = b := by dsimp [d,j,b];omega
  have he : 2*((j+d+1)*(j+1)) ≤ (marks w).card := by
    refine full H.orth (by dsimp [b] at hy;omega) ?_
    intro U hU hv
    by_contra hu
    have ht := H.least U hu hv
    rw [Signed.mem_box,hy] at hU
    unfold cost at ht
    dsimp [j,b] at *
    unfold cost at *
    omega
  rw [hy] at he
  have h₁ : j+1 = cost G-b := by dsimp [j,b]; omega
  have h₂ : b ≤ j+1 := by dsimp [b,j];omega
  have h₃ : cost G = b+(j+1) := by dsimp [b,j];omega
  change _ ∧ cost G*b < _
  constructor <;> nlinarith

lemma vertical (hn : cost G < (marks w).card) : 0 < G.natDegree := by
  by_contra! e
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero e)
  have h : G.coeff 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (Subtype.val_injective (p := fun x => x ∈ marks w))
    · intro i
      have := H.van _ i.property
      rwa [atMark,he,evalEval_C] at this
    rw [Fintype.card_coe]
    exact (coeff_bound G 0).trans_lt ((Nat.le_add_right _ _).trans_lt hn)
  exact H.irr.ne_zero (by rw [he,h,map_zero])

lemma grow_to_max (hc : 0 < cost G) (hr : 2*cost G ≤ r) :
    xdeg G ^ 2 + G.natDegree ^ 2 < (marks w).card := by
  obtain ⟨hn,hb⟩ := H.initial hc hr
  have hv := H.vertical hn
  let b := cost G/2
  let a := max (xdeg G) G.natDegree
  have ha : a ≤ cost G := by unfold cost; exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hm : b ≤ a := by unfold b a cost; omega
  have he (i : ℕ) (hi : b ≤ i) (hi' : i ≤ a) : cost G*i < (marks w).card := by
    induction i,hi using Nat.le_induction with
    | base => exact hb
    | succ i hi ih =>
      have he := ih (by omega)
      have hf : 2*((i+0+1)*(i+1)) ≤ (marks w).card := by
        refine full (j := i) (d := 0) H.orth (by omega) ?_
        intro U hU h
        rw [Signed.mem_box,Nat.add_zero] at hU
        have hd : G ∣ U := by
          refine divides_of_many H.irr hv.ne' (s := marks w) (y := fun z => z^p)
            Function.injective_id.injOn H.van h ?_
          refine lt_of_le_of_lt ?_ he
          unfold cost
          nlinarith [Nat.mul_le_mul_left G.natDegree hU.1,
            Nat.mul_le_mul_left (xdeg G) hU.2]
        by_contra hU'
        have hy := (natDegree_le_of_dvd hd hU').trans hU.2
        have hx : xdeg G ≤ i := by
          have hn' : swap U ≠ 0 := by simpa using hU'
          exact (natDegree_le_of_dvd (map_dvd swap hd) hn').trans hU.1
        exact hi'.not_gt (Nat.lt_succ_of_le (max_le hx hy))
      exact lt_of_lt_of_le (by nlinarith [show cost G < 2*(i+1) by dsimp [b] at hi; omega]) hf
  refine lt_of_le_of_lt ?_ (he a hm le_rfl)
  unfold cost
  nlinarith [Nat.mul_le_mul_left (xdeg G) (show xdeg G ≤ a from le_max_left _ _),
    Nat.mul_le_mul_left G.natDegree (show G.natDegree ≤ a from le_max_right _ _)]

lemma balanced [Fact p.Prime] [CharP K p] (D : OrderData K p)
    (hc : 0 < cost G) (hr : 2*cost G ≤ r) : xdeg G = G.natDegree := by
  have hv := H.vertical (H.initial hc hr).1
  refine Signed.equal_degree (p := p) (m := 1) H.irr rfl rfl hv Function.injective_id
    ?_ ?_ (H.grow_to_max hc hr)
  · intro z
    change z^(p^(1+1)) = z
    rw [pow_add,pow_one,pow_mul,D.twice]
  · simpa only [pow_one,id_eq,Van,atMark] using H.van

end Residual


end PaleyJoint.Grid
end

/-!
# Contact eliminates all larger components

After balancing the two degrees, only the existing square evaluation rank
is needed to propagate the lower bound up to half the residual order.
-/

noncomputable section

namespace PaleyJoint.Grid

open Finset Polynomial Polynomial.Bivariate PaleyCurve PaleyModes Module

variable {K : Type*} [Field K] [Fintype K] {p r d j : ℕ}
    {w : K → K} {F G : K[X][Y]}

namespace Residual

variable {b : ℕ} (H : Residual p r G w)
include H

lemma large_at (hx : xdeg G = b) (hy : G.natDegree = b)
    (hj : b ≤ j) (hr : 2*j ≤ r) (hb : 0 < b) (hn : 2*b*j < (marks w).card) :
    4*b*(j+1) ≤ (marks w).card+2*b^2 := by
  have he := rank (j := j) (d := 0) H.orth (by omega)
  have hd := Signed.dim_W (u := fun z : marks w => z.val) (v := fun z => z.val^p)
    (d := 0) (k := j) H.irr hx hy hb Subtype.val_injective
    (fun i => H.van _ i.property) (by
      rw [Fintype.card_coe,add_zero]; nlinarith)
  rw [ev,hd,Signed.len,Nat.add_zero] at he
  let u := j+1-b
  change 2*((j+1)*(j+1)-u*u) ≤ _ at he
  have hu : u+b = j+1 := by unfold u; omega
  have hp : u*u ≤ (j+1)*(j+1) := Nat.mul_self_le_mul_self (by omega)
  nlinarith [Nat.sub_add_cancel hp,congrArg (fun x : ℕ => x*x) hu]

lemma many (hx : xdeg G = b) (hy : G.natDegree = b) (hb : 0 < b)
    (hr : 4*b ≤ r) :
    2*b*(r+1) ≤ (marks w).card + 2*b^2 := by
  have hc : cost G = 2*b := by rw [cost,hx,hy,two_mul]
  have h (i : ℕ) (hi : b ≤ i) (hi' : 2*i ≤ r) : 2*b*i < (marks w).card := by
    induction i,hi using Nat.le_induction with
    | base =>
      have he := (H.initial (by omega) (by omega)).2
      simpa only [hc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using he
    | succ i hi ih =>
      have := H.large_at hx hy hi (by omega) hb (ih (by omega))
      nlinarith [Nat.mul_le_mul_left b hi]
  have he := H.large_at hx hy (j := r/2) (by omega) (by omega) hb (h _ (by omega) (by omega))
  exact le_trans (by nlinarith [Nat.mul_le_mul_left b (show r+1 ≤ 2*(r/2+1) by omega)]) he

lemma bilinear [Fact p.Prime] [CharP K p] (D : OrderData K p)
    {a : ℕ} (h₀ : 0 < cost G) (hc : cost G ≤ 2*a)
    (hp : 30*a < p) (hr : p ≤ 2*r+4*a+1) :
    xdeg G = 1 ∧ G.natDegree = 1 ∧ p+1 ≤ (marks w).card + 6*a := by
  have he := H.balanced D h₀ (by omega)
  let b := G.natDegree
  have ht : cost G = 2*b := by rw [cost,he,two_mul]
  have hb : 0 < b := by omega
  have hv : b ≤ a := by omega
  have hh := H.many he rfl hb (by omega)
  have hl : b*(p+1) ≤ (marks w).card + 6*a*b := by
    nlinarith [Nat.mul_le_mul_left b hr,Nat.mul_le_mul_right b hv]
  have he' : b = 1 := by
    by_contra h
    have hw := Contact.bound D.twice (b := b) (by omega) (by omega) H.irr he rfl H.van
    nlinarith [Nat.mul_le_mul_right b hv,Nat.mul_lt_mul_of_pos_right hp hb]
  rw [he',one_mul,mul_one] at hl
  exact ⟨he.trans he',he',hl⟩

end Residual

/-- Every mark lies on a bilinear component carrying almost p+1 marks.
The error depends on a square-root upper bound for the support. -/
theorem through [Fact p.Prime] [CharP K p] [DecidableEq K] (D : OrderData K p)
    {a : ℕ} (hc : (marks w).card < (a+1)^2) (hp : 30*a < p) (hw : Null w)
    {x : K} (hx : x ∈ marks w) :
    ∃ (G : K[X][Y]) (S : Finset K), Irreducible G ∧ xdeg G = 1 ∧ G.natDegree = 1 ∧
      S ⊆ marks w ∧ p+1 ≤ S.card + 6*a ∧ Van p S G ∧ atMark p G x = 0 := by
  obtain ⟨m,hm⟩ := D.odd
  have hu := expansion (D.moments (Fact.out : p.Prime) hm.symm hw)
  obtain ⟨G,v,H,he,hc',hv⟩ := residual hx hu hc (r := m-2*a) (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := H.bilinear D (H.positive he) hc' hp (by omega)
  exact ⟨G,marks v,H.irr,h₁,h₂,hv,h₃,H.van,he⟩

end PaleyJoint.Grid
end
