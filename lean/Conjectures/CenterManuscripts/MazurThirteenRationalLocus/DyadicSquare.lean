import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.DyadicSplit

namespace X13

open Polynomial
namespace Dyadic

lemma ratScale (k : ℤ) (s : ℕ) :
    rat (2^s * C k) = C ((k : ℚ)*2^s) := by
  rw [rm,rp,rt,rc,map_mul,map_pow]
  rw [map_ofNat,mul_comm]

lemma ratDelta (p z : ℤ[X]) :
    rat (delta p z) = (rat p+rat z*g)^2 - rat z^2*F := by
  rw [delta,rs,rp,ra,rm,ratG,rm,rp,ratF]

lemma scalarIntegral {p q : ℤ[X]} {x : ℚ} (hp : p.IsPrimitive)
    (he : rat q = rat p * C x) : ∃ b : ℤ, q = p*C b := by
  obtain ⟨z,hz,dz⟩ := integralDeg (n:=0) hp he (by simp)
  exact ⟨z.coeff 0,by conv_lhs => rw [hz,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dz)]⟩

lemma scalarRed {u p : ℤ[X]} {x : ℤ} (hu : red2 u ≠ 0)
    (e : u = p*C x) : red2 (C x) = 1 := by
  rw [e,dm] at hu
  have hc : (x : ZMod 2) ≠ 0 := by
    intro ex
    apply hu
    change red2 p * (Polynomial.map (Int.castRingHom (ZMod 2)) (C x)) = _
    rw [Polynomial.map_C]
    change red2 p * C (x : ZMod 2) = 0
    rw [ex,map_zero,mul_zero]
  have h : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  exact do' (ZMod.intCast_eq_one_iff_odd.mp (h _ hc))

lemma shapeSquare {u : ℤ[X]} (hu : Form u) (hs : SquareForm u) :
    ∃ (q : ℤ[X]) (b : ℤ), red2 q ≠ 0 ∧ q.natDegree ≤ 1 ∧
      u = q^2*C b ∧ red2 u = red2 q^2 := by
  obtain ⟨a,l,dl,he⟩ := hs
  obtain ⟨d,p,hd,ep⟩ := clearRat l
  have dp' : p.natDegree ≤ 1 := by
    rw [← degRat,ep]
    exact degConst _ dl
  have rp' : C (d:ℚ) * l = C (p.content : ℚ) * rat p.primPart := by
    rw [← ep,← rc,← rm,← p.eq_C_content_mul_primPart]
  have dn : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hr : rat u = rat (p.primPart^2) * C (a*(p.content:ℚ)^2/(d:ℚ)^2) := by
    have cc : ((d:ℚ)^2) * (a*(p.content:ℚ)^2/(d:ℚ)^2) = a*(p.content:ℚ)^2 := by
      field_simp
    apply mul_left_cancel₀ (show C ((d:ℚ)^2) ≠ (0:ℚ[X]) by simp [hd])
    rw [he,rp,mul_left_comm _ (rat p.primPart^2),← map_mul,cc,map_mul,map_pow,map_pow]
    linear_combination C a * (C (d:ℚ)*l + C (p.content:ℚ)*rat p.primPart) * rp'
  obtain ⟨b,hb⟩ := scalarIntegral (primSquare (isPrimitive_primPart p)) hr
  have hbr := scalarRed (primitiveN hu.1) hb
  exact ⟨p.primPart,b,primitiveN (isPrimitive_primPart p),by rwa [natDegree_primPart],
    hb,by rw [hb,dm,hbr,mul_one,dp]⟩

lemma diskEquation {u : ℤ[X]} {v : ℚ[X]} (hp : Pair u v)
    {H : ℤ[X]} {k : ℤ} {s : ℕ} {l : ℚ[X]} (dl : l.natDegree ≤ 1)
    (e : rat H = C ((k:ℚ)*2^s)*(v-g) + rat u*l) :
    ∃ T : ℤ[X], T.natDegree ≤ 4 ∧ delta H (2^s*C k) = u*T := by
  obtain ⟨hu,dv,w,dw,ew⟩ := hp
  have he : rat (delta H (2^s*C k)) =
      rat u * (C (2*((k:ℚ)*2^s)) * (v*l) + rat u * l^2 - C (((k:ℚ)*2^s)^2) * w) := by
    rw [ratDelta,ratScale,e,map_mul C (2:ℚ),map_ofNat,map_pow C ((k:ℚ)*2^s)]
    linear_combination -(C ((k:ℚ)*2^s))^2*ew
  have du : (rat u).natDegree ≤ 2 := by rw [degRat]; exact hu.2
  obtain ⟨T,ht,dt'⟩ := integralDeg (n:=4) hu.1 he
    (degSub (degSum (degConst _ (degProd dv dl)) (degProd du (degSquare dl))) (degConst _ dw))
  exact ⟨T,dt',ht⟩

lemma linearEnd {q A D : (ZMod 2)[X]} (hq : q ≠ 0) (dq : q.natDegree ≤ 1)
    (dD : D.natDegree ≤ 4) (e : q*D = A*red2 G) :
    ∃ l : (ZMod 2)[X], l.natDegree ≤ 1 ∧ A = q*l := by
  obtain ⟨l,hl⟩ := (coprimeG hq (by omega)).dvd_of_dvd_mul_right
    (y:=A) ⟨D,e.symm⟩
  refine ⟨l,?_,hl⟩
  have h : D = l*red2 G := mul_left_cancel₀ hq (by rw [e,hl,mul_assoc])
  rw [h] at dD
  by_cases hn : l = 0
  · simp [hn]
  rw [natDegree_mul hn irrG2.ne_zero,degG2] at dD
  omega

lemma excludeSquare {H q T : ℤ[X]} {s : ℕ} {k : ℤ}
    (hk : Odd k) (dH : H.natDegree ≤ 3) (hq : red2 q ≠ 0)
    (dq : q.natDegree ≤ 1) (dT : T.natDegree ≤ 4)
    (e : delta H (2^s*C k) = q^2*T)
    (hn : ¬ ∃ l : (ZMod 2)[X], l.natDegree ≤ 1 ∧ red2 H = red2 q^2*l) : False := by
  have dqr := (degRed q).trans dq
  have h0 : red2 H^2 = red2 q*(red2 q*red2 T) := by
    rw [redDatum e,sq (red2 q),mul_assoc]
  obtain ⟨j,A,B,hj,dA,dB,eH,caseH⟩ := stripPositive (b:=2) rfl dq dH s
    (linearFactor hq dqr (degProd dqr ((degRed _).trans dT)) h0)
  rw [eH] at e
  by_cases hjs : j=s
  · subst j
    obtain ⟨D,dD,hD⟩ := stripEnd hq (do' hk) dA dT e
    obtain ⟨l,dl,hl⟩ := linearEnd hq dqr dD hD
    apply hn
    exact ⟨l,dl,by rw [eH,da,dm,dm,dpp (Nat.succ_pos s),zero_mul,add_zero,hl];ring⟩
  · have hB := caseH.resolve_left hjs
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ s by omega)
    rw [ht,pow_add _ (j+1) t,mul_assoc ((2:ℤ[X])^(j+1))] at e
    have dBG : (B + (2^t*C k)*G).natDegree ≤ 3 := by
      rw [mul_assoc]
      exact degSum dB (degTwo _ (degConst _ degG))
    obtain ⟨D,W,_,dW,_,ew,_⟩ := stripMid (by decide) dq hq dA dT dBG e
    have eB : red2 B^2 = red2 q*red2 W := by rw [← redDelta B (2^t*C k),ew,dm]
    exact hB (linearFactor hq dqr ((degRed W).trans dW) eB)

end Dyadic

open X13.Dyadic

theorem nonsquare_disk {u : ℤ[X]} {v : ℚ[X]} {s : ℕ}
    (hp : Pair u v) (hd : Disk u v s) : ¬ SquareForm u := by
  intro hs
  obtain ⟨q,b,hq,dq,eu,er⟩ := shapeSquare hp.1 hs
  obtain ⟨k,H,l,hk,dH,dl,e,hn⟩ := hd
  obtain ⟨T,dT,et⟩ := diskEquation hp dl e
  rw [eu,mul_assoc] at et
  rw [er] at hn
  exact excludeSquare hk dH hq dq (degConst _ dT) et hn

end X13
