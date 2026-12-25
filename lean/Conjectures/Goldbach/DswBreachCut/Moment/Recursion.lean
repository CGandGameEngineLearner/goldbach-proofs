import Conjectures.Goldbach.DswBreachCut.Moment.Weak
import Conjectures.Goldbach.DswBreachCut.Moment.Diagonal
import Conjectures.Goldbach.DswBreachCut.Moment.Primitive
import Conjectures.Goldbach.DswBreachCut.Moment.Shared

-- SPDX-License-Identifier: Apache-2.0
-- Source by jj0826, revision fd8f59286b. Adapted below with renamed namespaces
-- and consolidated modules for the polynomial fourth moment.
-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongMomentExplicit6
namespace BreachPort
section
-- LongMomentExplicit6
open Finset Polynomial DSWSharedEnd Seat6Conclude Score4DSW DSWWeak
noncomputable section
namespace Seat6Long
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma sample_w {r j:ℕ} (hR:0<r) {x:K[X]×K[X]×K[X]} (hx:x∈sample K r j) :
   x.2.2≠0 ∧ x.2.2.natDegree<x.2.1.natDegree := by
  obtain ⟨_,h⟩:=mem_product.mp hx
  obtain ⟨hm,hc⟩:=mem_filter.mp h
  obtain ⟨hM,hw⟩:=mem_product.mp hm
  obtain ⟨hMon,hdeg⟩:=Mi.miff.mp hM
  have hn:x.2.2≠0 := by
    intro he;rw [he,isCoprime_zero_left] at hc
    have z:=natDegree_eq_zero_of_isUnit hc
    omega
  exact ⟨hn,hdeg.symm ▸ (natDegree_lt_iff_degree_lt hn).mpr (Mi.memV.mp hw)⟩
theorem moment_explicit (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (a H r j d k:ℕ)
    (hR:0<r) (hH:0<H) (hHa:H≤a) (hk:0<k) (hd:d≤a) (hl:a-H<d) (L:ℝ)
    (hL:∀u∈Mi.V K j,cap u a H r k≤L) :
    let q:ℝ:=Fintype.card K
    let T:ℝ:=env (Fintype.card K) k (H+(a-d))
    let U:=2*(ds.card:ℝ)*q^3*(H:ℝ)^2*L^2
    degreeMoment ψ f b a H d r j ds ≤ U/q^(a+H)*(2*T*primeConstant (2*ds.card)/q^(d+j) + q^r/q^(a+H)) := by
  intro q T U
  let Pts:=primes K d
  let pts:=sample K r j
  let S:=fun x:K[X]×K[X]×K[X]=>∑P∈Pts,‖markedRow ψ f b a H d ds P x.1 x.2.1 x.2.2‖^2
  have hq:0<q:=by dsimp [q];exact_mod_cast Fintype.card_pos (α:=K)
  have hU:0≤U:=by dsimp [U];positivity
  have hP (P) (hp:P∈Pts) := mem_filter.mp hp
  have hcap (x) (hx:x∈pts) : S x ≤ U*q^(a+H) := by
    obtain ⟨hm,hr⟩:=Mi.miff.mp (c_mem hx)
    obtain ⟨hw,hw'⟩:=sample_w hR hx
    have hCap:=hL x.1 (mem_product.mp hx).1
    have hL0:= (cap_nonneg x.1 a H r k).trans hCap
    let B:=2*q*H*q^H*L
    have hB:0≤B:=by dsimp [B];positivity
    let F:=fun P:K[X]=>‖markedRow ψ f b a H d ds P x.1 x.2.1 x.2.2‖
    have hsup (P) (hp:P∈Pts) : F P≤B := by
      obtain ⟨hP,irr⟩:=hP P hp
      obtain ⟨hmon,hdeg⟩:=Mi.miff.mp hP
      have z:=marked_sup ψ ha hn hnt f hf b hb ds x.1 x.2.1 x.2.2 P a H r d k hm hr hmon hdeg irr.prime hl hd hw hw' hH hHa hk
      refine z.trans ?_;dsimp only [B,q]
      calc _ ≤ (Fintype.card K:ℝ)*H*(2*((Fintype.card K:ℝ)^H*L)) := by gcongr
           _ = _ := by ring
    have hsum: ∑P∈Pts,F P ≤ (ds.card:ℝ)*(q*H*(q^(a+1)*L)) := by
      have z:=long_total ψ ha hn hnt f hf b hb ds x.1 x.2.1 x.2.2 a H r k hm hr hw hw' hH hHa hk Pts (by
        intro P hp;obtain ⟨hmo,hd'⟩:=Mi.miff.mp (hP P hp).1;exact ⟨hmo,(hP P hp).2.prime,hd'.trans_le hd⟩)
      have hh (P) (hp:P∈Pts) : P.natDegree=d := (Mi.miff.mp (hP P hp).1).2
      simp only [Finset.sum_congr rfl (fun P hp=>congrArg (fun e=>‖markedRow ψ f b a H e ds P x.1 x.2.1 x.2.2‖) (hh P hp))] at z
      exact z.trans (by dsimp only [q];gcongr)
    calc S x ≤ ∑ P∈Pts,B*F P := by
             apply sum_le_sum;intro P hp;change F P^2≤B*F P;rw [sq];exact mul_le_mul_of_nonneg_right (hsup P hp) (norm_nonneg _)
         _ = B*∑P∈Pts,F P := (Finset.mul_sum ..).symm
         _ ≤ B*((ds.card:ℝ)*(q*H*(q^(a+1)*L))) := mul_le_mul_of_nonneg_left hsum hB
         _ = _ := by dsimp [U,B];rw [pow_add,pow_succ];ring
  have hraw (x) (_:x∈pts): 0≤S x := sum_nonneg (fun _ _=>sq_nonneg _)
  have hs : ∑ x∈pts,S x^2 ≤ (U*q^(a+H))*(∑P∈Pts,markedIntegral ψ f b a H d r j ds P) := by
    calc _ ≤ ∑x∈pts,(U*q^(a+H))*S x := by apply sum_le_sum;intro x hx;rw [sq];exact mul_le_mul_of_nonneg_right (hcap x hx) (hraw x hx)
         _ = _ := by
             rw [←mul_sum];congr 1;dsimp only [S];rw [sum_comm]
             apply sum_congr rfl
             intro P hp
             simp only [pts,sample,markedIntegral,sum_product,sum_filter]
  have hmean:=long_mean ψ ha hn hnt f b hf hb ds Pts a H d r j k hd hHa hl (filter_subset _ _) hk
  let V:= 2*T*primeConstant (2*ds.card)/q^(d+j) + q^r/q^(a+H)
  change _/q^(2*(a+H)+r+j) ≤ V at hmean
  change (∑x∈pts,S x^2)/q^(4*(a+H)+r+j) ≤ _
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
  calc _ = U/q^(a+H)*((∑ P∈Pts,markedIntegral ψ f b a H d r j ds P)/q^(2*(a+H)+r+j)) := by
             rw [show 4*(a+H)+r+j=(a+H)+(a+H)+(2*(a+H)+r+j) by omega,pow_add,pow_add]
             field_simp <;> simp only [pow_add] <;> ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity)
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongShellBudget6
namespace BreachPort
section
-- LongShellBudget6
open Finset Polynomial Filter DSWWeak
open scoped Classical Topology
noncomputable section
namespace Seat6Long
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma scale_shell (q Z U C:ℝ) (N P r t:ℕ) (hq:1≤q) (hU:0≤U) (hC:0≤C)
    (ht:t≤N+P) (htr:t+r≤N+N) (hz:Z≤U/q^N*(C/q^P+q^r/q^N)) :
    q^t*Z ≤ U*(C+1) := by
  have hq0:0<q:=by linarith
  have h1:q^t/(q^N*q^P)≤1:=by rw [div_le_one (by positivity),←pow_add];exact pow_le_pow_right₀ hq ht
  have h2:q^t*q^r/(q^N*q^N)≤1:=by rw [div_le_one (by positivity),←pow_add,←pow_add];exact pow_le_pow_right₀ hq htr
  calc _ ≤ q^t*(U/q^N*(C/q^P+q^r/q^N)) := mul_le_mul_of_nonneg_left hz (by positivity)
       _ = U*(C*(q^t/(q^N*q^P))+q^t*q^r/(q^N*q^N)) := by field_simp
       _ ≤ U*(C*1+1) := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hC) h2) hU
       _ = _ := by ring
lemma polynomial_loss (s q H m c T:ℝ) (hs:2≤s) (hq:0≤q) (hq':q≤s) (hH:0≤H) (hH':H≤s)
    (hm:0≤ m) (hm':m≤s) (hc:0≤c) (hc':c≤s) (hT:0≤T) (hT':T≤s) :
    (2*m*q^3*H^2*(2*s)^2)*(2*T*c+1) ≤ s^16 := by
  have hs0:0≤s:=by linarith
  have hbase:2*m*q^3*H^2*(2*s)^2 ≤ s^11 := by
    calc _ ≤ s*s*s^3*s^2*(s*s)^2 := by gcongr
         _ = s^11 := by ring
  have h2:2*T*c+1≤s^5:=by
    calc _ ≤ s*s*s+1 := by gcongr
         _ ≤ s^3+s^3 := by rw [show s*s*s=s^3 by ring];gcongr;exact one_le_pow₀ (by linarith)
         _ ≤ s*s^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (pow_nonneg hs0 3)]
         _ ≤ s^5 := by calc _ = s^4 := by ring
                            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  calc _ ≤ s^11*s^5 := mul_le_mul hbase h2 (by positivity) (by positivity)
       _ = _ := by ring
theorem uniform_gates (κ δ:ℝ) (hκ:0<κ) (hδ:0<δ) :
    ∃ (M k:ℕ), 1≤κ*(M:ℝ) ∧ 0<k ∧ ∀ᶠ n:ℕ in atTop, let q:ℝ:=Fintype.card K
      let s:=q^(δ/16*(n:ℝ))
      0<n ∧ 2≤s ∧ q≤s ∧ (n:ℝ)≤s ∧ (M:ℝ)≤s ∧ primeConstant (2*M)≤s ∧ s^16=q^(δ*n) ∧
      ∀ e:ℕ,e≤10*n → env (Fintype.card K) k e≤s := by
  let q:ℝ:=Fintype.card K
  let c:=δ/16
  have hc:0<c:=by dsimp[c];positivity
  have hq:1<q:=by dsimp[q];exact_mod_cast Fintype.one_lt_card (α:=K)
  obtain ⟨M,hM⟩:=exists_nat_gt (1/κ)
  have hM':1≤κ*(M:ℝ):=by have h:=(div_lt_iff₀ hκ).mp hM;linarith
  obtain ⟨k,hk,he⟩:=tau_uniform (K:=K) c hc 10
  have hg:Tendsto (fun n:ℕ=>q^(c*(n:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one q hq).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc)
  refine ⟨M,k,hM',hk,?_⟩
  filter_upwards [he,hg.eventually_ge_atTop 2,hg.eventually_ge_atTop q,hg.eventually_ge_atTop (M:ℝ),
    hg.eventually_ge_atTop (primeConstant (2*M)),eventually_ge_atTop (1:ℕ)] with n hg h2 hq' hm hpc hn
  change 0<n ∧ 2≤q^(c*(n:ℝ)) ∧ q≤_ ∧ (n:ℝ)≤_ ∧ (M:ℝ)≤_ ∧ primeConstant (2*M)≤_ ∧ _ ∧ _
  have hn1: (n:ℝ) ≤ ((n:ℝ)+1)^((Fintype.card K)^k) * (2:ℝ)^(n/k) := by
    have hpos : 0<(Fintype.card K)^k := pow_pos Fintype.card_pos _
    calc _ ≤ (n:ℝ)+1 := by linarith
         _ = ((n:ℝ)+1)^1 := (pow_one _).symm
         _ ≤ ((n:ℝ)+1)^((Fintype.card K)^k) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hpos
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨hn,h2,hq',hn1.trans (hg n (by omega)),hm,hpc,?_,?_⟩
  · rw [←Real.rpow_natCast (q^(c*(n:ℝ))) 16,←Real.rpow_mul (by linarith:0≤q)]
    congr 1;dsimp[c];ring
  · intro e h;simpa only [env,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using hg e h
lemma constant_mono : Monotone primeConstant := by
  intro m l h
  unfold primeConstant
  exact (summable_shifted m).tsum_le_tsum (fun i=>div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) i]) h) (by positivity)) (summable_shifted l)
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.LongSharedTerminal6
namespace BreachPort
section
-- LongSharedTerminal6
open Finset Polynomial Filter DSWStrong DSWWeak DSWSharedEnd
open scoped Classical Topology
noncomputable section
namespace Seat6Long
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem long_degreeBound (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (κ:ℝ) (hκ:0<κ) : degreeBound true ψ κ := by
  intro η hη hη' δ hδ
  obtain ⟨M,k,hκM,hk,hg⟩:=uniform_gates (K:=K) κ δ hκ hδ
  obtain ⟨N,hN⟩:=eventually_atTop.mp hg
  obtain ⟨N',hN'⟩:=values_bdd ψ ha hn hnt κ η hκ hη hη'
  refine ⟨max N N',?_⟩
  intro n hnorm D t q heq _ j _ hj r hr e he d hd hlong F hF
  obtain ⟨hn0,h2,hqS,hnS,hMS,hpcS,hS16,htau⟩:=hN n ((le_max_left ..).trans hnorm)
  have hq:1<q:=by dsimp[q];exact_mod_cast Fintype.one_lt_card (α:=K)
  have hq0:0<q:=by linarith
  let s:=q^(δ/16*(n:ℝ))
  have hs0:0≤s:=by dsimp [s];positivity
  have h1:1≤s:=by linarith [show 2≤s from h2]
  have ht4:t≤4*D.H := min_le_left ..
  have hta:t≤2*(D.a+D.H) := ((min_le_right ..).trans (min_le_left ..) : t≤2*(D.a+D.H)-D.r).trans (Nat.sub_le ..)
  have hwin:=mem_Icc.mp hr
  change D.a-D.H+t-j≤r ∧ r≤2*(D.a+D.H)-t at hwin
  have hHa:=D.hHa
  have hH:=D.hH
  have han:=D.han
  have hr':0<r:=by omega
  have hld:D.a-D.H<d:=hlong
  have hda:d≤D.a:=by obtain ⟨m,hm⟩:=Multiset.exists_cons_of_mem hd;rw [hm,Multiset.sum_cons] at heq;omega
  have huc (u:K[X]) (hu:u∈Mi.V K (j+e)) : cap u D.a D.H r k≤2*s := by
    have hud:u.natDegree≤j+e := by
      by_cases hz:u=0
      · simp [hz]
      · exact ((natDegree_lt_iff_degree_lt hz).mpr (Mi.memV.mp hu)).le
    have hdeg:=natDegree_mul_le (p:=(X:K[X])^(D.a-D.H)) (q:=u)
    rw [natDegree_X_pow] at hdeg
    unfold cap
    have hc:=htau (r+max (D.a+1) ((X:K[X])^(D.a-D.H)*u).natDegree) (by omega)
    linarith [show env (Fintype.card K) k (r+max (D.a+1) ((X:K[X])^(D.a-D.H)*u).natDegree)≤s from hc]
  let Z:=degreeMoment ψ F D.b D.a D.H d r (j+e) D.ds
  let T:=env (Fintype.card K) k (D.H+(D.a-d))
  let U:=2*(D.ds.card:ℝ)*q^3*(D.H:ℝ)^2*(2*s)^2
  let C:=2*T*primeConstant (2*D.ds.card)
  have hT:0≤T:=by dsimp[T,env];positivity
  have hU:0≤U:=by dsimp[U];positivity
  have hpc:0≤primeConstant (2*D.ds.card):=tsum_nonneg fun _=>by positivity
  have hC:0≤C:=by dsimp [C];positivity
  have hz:=moment_explicit ψ ha hn hnt F hF D.b D.hb D.ds D.a D.H r (j+e) d k hr' hH hHa hk hda hld (2*s) huc
  change Z ≤ U/q^(D.a+D.H)*(C/q^(d+(j+e))+q^r/q^(D.a+D.H)) at hz
  have hzt:=scale_shell q Z U C (D.a+D.H) (d+(j+e)) r t hq.le hU hC (by omega) (by omega) hz
  have hmnat:=length_bound D.ds κ n M hn0 hκ hκM D.hd (heq.trans_le han)
  have hmsc:(D.ds.card:ℝ)≤s := (show (D.ds.card:ℝ)≤M by exact_mod_cast hmnat).trans hMS
  have hps:primeConstant (2*D.ds.card) ≤ s:=(constant_mono (Nat.mul_le_mul_left _ hmnat)).trans hpcS
  have hTs:T≤s:=htau (D.H+(D.a-d)) (by omega)
  have hsmall:=polynomial_loss s q (D.H:ℝ) D.ds.card (primeConstant (2*D.ds.card)) T h2 hq0.le hqS
    (Nat.cast_nonneg _) ((show (D.H:ℝ)≤n from by exact_mod_cast hHa.trans han).trans hnS)
    (Nat.cast_nonneg _) hmsc hpc hps hT hTs
  have hZ:0≤Z:=by dsimp[Z,degreeMoment]; exact div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity)
  have hMstar:1≤Mstar ψ κ η n:=one_le_M (hN' n ((le_max_right ..).trans hnorm))
  calc q^((1-η)*(t:ℝ))*Z ≤ q^t*Z := by
         apply mul_le_mul_of_nonneg_right _ hZ
         rw [←Real.rpow_natCast q t];apply Real.rpow_le_rpow_of_exponent_le hq.le
         exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
       _ ≤ U*(C+1) := hzt
       _ ≤ s^16 := hsmall
       _ = q^(δ*(n:ℝ)) := hS16
       _ ≤ _ := by
         apply le_mul_of_one_le_right (by positivity)
         exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hq0.le _) (zero_le_one.trans hMstar))
end Seat6Long
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedHolderFull
namespace BreachPort
section
-- SharedHolderFull
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


def mixedMark (ψ:K→ℂ) (f₀ f₁ f₂ f₃:K[X]→ℂ) (β:K→ℂ)
    (a H d r j:ℕ) (ds:Multiset ℕ) : ℝ :=
   (∑x∈Seat6Conclude.sample K r j,
     (∑P∈primes K d, ‖Score4DSW.markedRow ψ f₀ β a H d ds P x.1 x.2.1 x.2.2‖*
                     ‖Score4DSW.markedRow ψ f₁ β a H d ds P x.1 x.2.1 x.2.2‖)*
      (‖Seat6Mixed.valR ψ β a H r ds f₂ x‖*‖Seat6Mixed.valR ψ β a H r ds f₃ x‖)) /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j)
theorem holder (ψ:K→ℂ) (f₀ f₁ f₂ f₃:K[X]→ℂ) (β:K→ℂ)
    (a H d r j:ℕ) (ds:Multiset ℕ) :
    (mixedMark ψ f₀ f₁ f₂ f₃ β a H d r j ds)^4 ≤
     (degreeMoment ψ f₀ β a H d r j ds*degreeMoment ψ f₁ β a H d r j ds)*
        (DSWMain.K4 ψ f₂ β a H ds r j*DSWMain.K4 ψ f₃ β a H ds r j) := by
  let s:=Seat6Conclude.sample K r j
  let p:=primes K d
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H)+r+j)
  have hq:0≤1/Q:=by dsimp [Q];positivity
  let l (x:Seat6Mixed.Obs K) (P:K[X]):=Score4DSW.markedRow ψ f₀ β a H d ds P x.1 x.2.1 x.2.2
  let r' (x:Seat6Mixed.Obs K) (P:K[X]):=Score4DSW.markedRow ψ f₁ β a H d ds P x.1 x.2.1 x.2.2
  let R:=Seat6Mixed.valR ψ β a H r ds
  have hh:=Score4DSW.four_row s p (fun _=>1/Q) l r' (R f₂) (R f₃) (fun _ _=>hq)
  have mean (F:Seat6Mixed.Obs K→ℝ):Score4DSW.avg s (fun _=>1/Q) F=(∑x∈s,F x)/Q :=by
    unfold Score4DSW.avg;rw [←mul_sum];ring
  have hr (f:K[X]→ℂ):(∑x∈s,‖R f x‖^4)/Q = DSWMain.K4 ψ f β a H ds r j :=by
    simp only [s,Q,Seat6Conclude.sample,Seat6Mixed.valR,R,sum_product,sum_filter,DSWMain.K4]
  dsimp only at hh
  simp only [mean,hr] at hh
  exact hh
theorem aggregate (ψ:K→ℂ) (f₀ f₁ f₂ f₃:K[X]→ℂ) (β:K→ℂ)
    (a H d r j:ℕ) (ds:Multiset ℕ) (scale big x y:ℝ)
    (hs:0≤scale) (hb:1≤big) (hx:0≤x) (hy:0≤y)
    (h0:scale*degreeMoment ψ f₀ β a H d r j ds≤big*(1+y^2*x))
    (h1:scale*degreeMoment ψ f₁ β a H d r j ds≤big*(1+y^2*x))
    (h2:scale*DSWMain.K4 ψ f₂ β a H ds r j≤x)
    (h3:scale*DSWMain.K4 ψ f₃ β a H ds r j≤x) :
    scale*mixedMark ψ f₀ f₁ f₂ f₃ β a H d r j ds ≤ big*(Real.sqrt x+y*x) :=by
  let m:=mixedMark ψ f₀ f₁ f₂ f₃ β a H d r j ds
  let D:=(fun F=>degreeMoment ψ F β a H d r j ds)
  let W:=(fun F=>DSWMain.K4 ψ F β a H ds r j)
  have hD(F):0≤D F:=by dsimp[D,degreeMoment];positivity
  have hW(F):0≤W F:=DSWMain.K4_nonneg ..
  have hb0:0≤big:=zero_le_one.trans hb
  have hx0:=Real.sqrt_nonneg x
  have hx2:=Real.sq_sqrt hx
  have hn:0≤1+y^2*x:=by positivity
  let T:=big*(Real.sqrt x+y*x)
  have ht:0≤T:=mul_nonneg hb0 (add_nonneg hx0 (mul_nonneg hy hx))
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) ht
  calc
    (scale*m)^4 ≤ scale^4*((D f₀*D f₁)*(W f₂*W f₃)) := by
      rw [mul_pow];apply mul_le_mul_of_nonneg_left (holder ..) (by positivity)
    _ = ((scale*D f₀)*(scale*D f₁))*((scale*W f₂)*(scale*W f₃)) := by ring
    _ ≤ ((big*(1+y^2*x))*(big*(1+y^2*x)))*(x*x) :=by
      exact mul_le_mul (mul_le_mul h0 h1 (mul_nonneg hs (hD _)) (mul_nonneg hb0 hn))
        (mul_le_mul h2 h3 (mul_nonneg hs (hW _)) hx) (mul_nonneg (mul_nonneg hs (hW _)) (mul_nonneg hs (hW _))) (mul_nonneg (mul_nonneg hb0 hn) (mul_nonneg hb0 hn))
    _ ≤ T^4 :=by
      have hsum : big*(1+y^2*x)*x ≤ T^2 := by
        have hb2:big≤big^2:=by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
        have hsmall : (1+y^2*x)*x ≤ (Real.sqrt x+y*x)^2:=by nlinarith [mul_nonneg hx0 (mul_nonneg hy hx)]
        dsimp [T];rw [mul_pow]
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hsmall hb0).trans (mul_le_mul_of_nonneg_right hb2 (sq_nonneg _))
      have hz:=pow_le_pow_left₀ (by positivity : 0 ≤ big*(1+y^2*x)*x) hsum 2
      nlinarith only [hz]
end
end DSWSharedEnd
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedActualMixed
namespace BreachPort
section
-- SharedActualMixed
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem ordinary_in_window (ψ:K→ℂ) {κ η:ℝ} {n:ℕ} (D:Datum K κ n) (hη:η≤1)
    (hBdd:BddAbove (values ψ κ η n)) (j r e:ℕ)
    (hj:j<tauN D.a D.H D.r D.j) (hr:r∈win D.a D.H (tauN D.a D.H D.r D.j) j)
    (F:K[X]→ℂ) (hF:∀p,‖F p‖≤1) :
    (Fintype.card K:ℝ)^((1-η)*(tauN D.a D.H D.r D.j:ℝ))*DSWMain.K4 ψ F D.b D.a D.H D.ds r (j+e) ≤
       Mstar ψ κ η n := by
  let t:=tauN D.a D.H D.r D.j
  change r∈Icc (D.a-D.H+t-j) (2*(D.a+D.H)-t) at hr
  obtain ⟨h₁,h₂⟩:=mem_Icc.mp hr
  have hh:=D.hHa
  have t4 : t≤4*D.H :=min_le_left _ _
  have tN : t≤2*(D.a+D.H)-D.r :=(min_le_right ..).trans (min_le_left ..)
  have tr : t≤tauN D.a D.H r (j+e) := by unfold DSWStrong.tauN;omega
  let D':Datum K κ n :={D with f:=F,r:=r,j:=j+e,hf:=hF,hr:=by change j<t at hj;omega,hr':=by omega}
  have ht':((1-η)*(t:ℝ))≤(1-η)*(tauN D.a D.H r (j+e):ℝ):=
    mul_le_mul_of_nonneg_left (by exact_mod_cast tr) (sub_nonneg.mpr hη)
  have hq:1≤(Fintype.card K:ℝ):=by exact_mod_cast Fintype.card_pos (α:=K)
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq ht') (DSWMain.K4_nonneg ..)).trans
    (scaled_le_M hBdd D')
theorem mixed_in_window (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hne:∃x,ψ x≠1) (κ:ℝ) (hκ:0<κ)
    (short:degreeBound false ψ κ) (long:degreeBound true ψ κ)
    (η δ:ℝ) (hη:0<η) (hη':η<1) (hδ:0<δ) :
    ∃N:ℕ,∀n≥N,∀D:Datum K κ n,
    let t:=tauN D.a D.H D.r D.j
    let q:ℝ:=Fintype.card K
    D.ds.sum=D.a→D.j<t→∀j,D.j≤j→j<t→∀r∈win D.a D.H t j,∀e≤1,∀d∈D.ds,
    ∀ f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→(∀p,‖f₂ p‖≤1)→(∀p,‖f₃ p‖≤1)→
    q^((1-η)*(t:ℝ))*mixedMark ψ f₀ f₁ f₂ f₃ D.b D.a D.H d r (j+e) D.ds ≤
       q^(δ*(n:ℝ))*(Real.sqrt (Mstar ψ κ η n)+q^(-η*κ*(n:ℝ))*Mstar ψ κ η n) := by
  obtain ⟨N1,h₁⟩:=short η hη hη' δ hδ
  obtain ⟨N2,h₂⟩:=long η hη hη' δ hδ
  obtain ⟨N3,h₃⟩:=values_bdd ψ ha hn hne κ η hκ hη hη'
  refine ⟨max N1 (max N2 N3),?_⟩
  intro n hnn D t q hsum hj j hj0 hj' r hr e he d hd f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃
  let sc:=q^((1-η)*(t:ℝ))
  let M:=Mstar ψ κ η n
  let E:=q^(-η*κ*(n:ℝ))
  have hq1 : 1≤q :=by dsimp [q];exact_mod_cast Fintype.card_pos (α:=K)
  have hq:0<q:=zero_lt_one.trans_le hq1
  have hs:0≤sc:=(Real.rpow_pos_of_pos hq _).le
  have hE:0≤E:=(Real.rpow_pos_of_pos hq _).le
  have hbdd:=h₃ n (by omega)
  have hM:0≤M:=zero_le_one.trans (one_le_M hbdd)
  have hE2:E^2=q^(-(2*η*κ)*(n:ℝ)):=by dsimp[E];rw [sq,←Real.rpow_add hq];congr 1;ring
  have hv (F:K[X]→ℂ) (hF:∀p,‖F p‖≤1):
      sc*degreeMoment ψ F D.b D.a D.H d r (j+e) D.ds ≤ q^(δ*(n:ℝ))*(1+E^2*M) :=by
    rw [hE2]
    by_cases h:d≤D.a-D.H
    · exact h₁ n (by omega) D hsum hj j hj0 hj' r hr e he d hd h F hF
    · exact h₂ n (by omega) D hsum hj j hj0 hj' r hr e he d hd (lt_of_not_ge h) F hF
  exact aggregate ψ f₀ f₁ f₂ f₃ D.b D.a D.H d r (j+e) D.ds sc (q^(δ*n)) M E hs
    (Real.one_le_rpow hq1 (mul_nonneg hδ.le (Nat.cast_nonneg _))) hM hE
    (hv _ hf₀) (hv _ hf₁) (ordinary_in_window ψ D hη'.le hbdd j r e hj' hr _ hf₂)
    (ordinary_in_window ψ D hη'.le hbdd j r e hj' hr _ hf₃)
end
end DSWSharedEnd
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedSelectorGoal
namespace BreachPort
section
-- SharedSelectorGoal
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def selectorCost (m:ℕ):ℝ := 6*(24*(m:ℝ)+1)*5^(4*m)*(max 1 m:ℕ)


def selector (ψ:K→ℂ) : Prop :=
  ∀f:K[X]→ℂ,∀b:K→ℂ,∀a H r j:ℕ,∀ds:Multiset ℕ,
   ds.sum=a → (∀p,‖f p‖≤1) → ∀Z:ℝ,0≤Z →
   (∀d∈ds,∀f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→
    (∀p,‖f₂ p‖≤1)→(∀p,‖f₃ p‖≤1)→mixedMark ψ f₀ f₁ f₂ f₃ b a H d r j ds ≤ Z) →
   |DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ f b a H ds r j| ≤ selectorCost ds.card*Z
theorem sample_empty (p : Rows K → Prop) (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ) (hd:ds.sum≠a) :
 DSWSharedReal.sample p ψ f b a H ds r j=0 := by
  rw [sample_selected _ ψ ha hn hne];try dsimp only
  rw [sum_eq_zero (fun x hx=> ?_)]
  · simp
  · have hh : Score5Actual.wt f b H ds x=0:=by
      by_contra hw;apply hd
      rw [←Score5Branch.active_type f b H ds x hw 0,Seat6PrimitiveRow.dt,sum_natDegree_normalizedFactors]
      exact (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 (0:Fin 4))).1).2
    change wt4 (rowweight f b H ds) x=0 at hh
    split_ifs <;>simp [hh]
end
end DSWSharedEnd
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.StrongShortChildren
namespace BreachPort
section
-- StrongShortChildren
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem scale_child (ψ:K → ℂ) {κ η δ:ℝ} {n:ℕ} (hη:0<η) (hη':η<1)
    (hB:BddAbove (values ψ κ η n)) (a H r j d:ℕ) (t v c:ℝ)
    (ht:0≤t) (hv:2*(d:ℝ)≤v) (hc:v≤c) (hH:0<H) (hHa:H≤a) (han:a≤n) (hr:0<r)
    (hz:t-v ≤ DSWWeak.tauR a H r j)
    (ds:Multiset ℕ) (hd:∀ l ∈ ds,κ*(n:ℝ)<(l:ℝ)) (f:K[X] → ℂ) (b:K → ℂ)
    (hf:∀ p,‖f p‖≤1) (hb:∀ w,‖b w‖≤1)
    (hout:2*(a+H)≤r → DSWMain.K4 ψ f b a H ds r j≤(Fintype.card K:ℝ)^(δ*n-DSWWeak.tauR a H r j)) :
    (Fintype.card K:ℝ)^((1-η)*t-c)*DSWMain.K4 ψ f b a H ds r j ≤
      (Fintype.card K:ℝ)^(δ*n)+(Fintype.card K:ℝ)^(-2*η*d)*Mstar ψ κ η n := by
  let q:ℝ:=Fintype.card K
  have hq:1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp:0<q:=zero_lt_one.trans hq
  let z:=DSWWeak.tauR a H r j
  let F:=DSWMain.K4 ψ f b a H ds r j
  have hF:0≤F:=DSWMain.K4_nonneg ..
  have hm:0≤Mstar ψ κ η n:=zero_le_one.trans (one_le_M hB)
  change q^((1-η)*t-c)*F ≤ q^(δ*n)+q^(-2*η*d)*Mstar ψ κ η n
  by_cases hin:r≤2*(a+H)
  · let D:Datum K κ n:=⟨a,H,r,j,ds,f,b,hH,hHa,han,hr,hin,hd,hf,hb⟩
    have htM:=scaled_le_M hB D
    change q^((1-η)*(tauN a H r j:ℝ))*F≤_ at htM
    rw [tauN_cast a H r j hin] at htM
    have hdiff:(1-η)*t-c ≤ -2*η*d+(1-η)*z := by
      change t-v≤z at hz
      nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hη'.le),
        mul_le_mul_of_nonneg_left hv hη.le]
    calc _ ≤ q^(-2*η*d+(1-η)*z)*F :=
             mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq.le hdiff) hF
         _ = q^(-2*η*d)*(q^((1-η)*z)*F) := by rw [Real.rpow_add hp,mul_assoc]
         _ ≤ q^(-2*η*d)*Mstar ψ κ η n := mul_le_mul_of_nonneg_left htM (Real.rpow_nonneg hp.le _)
         _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg hp.le _)
  · have out:=hout (by omega)
    calc _ ≤ q^((1-η)*t-c)*q^(δ*n-z) := mul_le_mul_of_nonneg_left out (Real.rpow_nonneg hp.le _)
         _ ≤ q^(δ*n) := by
            rw [←Real.rpow_add hp]
            apply Real.rpow_le_rpow_of_exponent_le hq.le
            change t-v ≤ z at hz
            nlinarith [mul_nonneg hη.le ht]
         _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hp.le _) hm)

theorem short_children (ψ : K → ℂ) (hadd : ∀  x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀ x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ η δ:ℝ) (hκ:0<κ) (hη:0<η) (hη':η<1) (hδ:0<δ) :
    ∃ N:ℕ, ∀ n≥N, ∀ D:Datum K κ n, ∀ j r d e:ℕ,
    let t:=tauN D.a D.H D.r D.j
    let q:ℝ:=Fintype.card K
    j<t → r ∈ win D.a D.H t j → d≤D.a-D.H →
    ∀ ds:Multiset ℕ, (∀ l ∈ ds,κ*(n:ℝ)<(l:ℝ)) →  ∀ (f:K[X] → ℂ)(b:K → ℂ),
    (∀ p,‖f p‖≤1) → (∀ w,‖b w‖≤1) →
    (q^((1-η)*(t:ℝ)-2*d)*DSWMain.K4 ψ f b (D.a-d) D.H ds r (j+e)≤
       q^(δ*n)+q^(-2*η*d)*Mstar ψ κ η n) ∧
    (d<D.H → q^((1-η)*(t:ℝ)-6*d)*DSWMain.K4 ψ f b (D.a-d) (D.H-d) ds r (j+e)≤
       q^(δ*n)+q^(-2*η*d)*Mstar ψ κ η n) := by
  obtain ⟨B,hB⟩:=values_bdd ψ hadd hnorm hne κ η hκ hη hη'
  obtain ⟨U,hU⟩:=DSWWeak.actual_weak_terminal ψ hadd hnorm hne κ δ hκ hδ
  refine ⟨max B U,?_⟩
  intro n hn D j r d e t q hj hr hd ds hds f b hf hb
  have hbdd:=hB n ((le_max_left ..).trans hn)
  have hweak:=hU n ((le_max_right ..).trans hn)
  have ht4:t≤4*D.H := min_le_left _ _
  have ht2:t≤2*(D.a+D.H)-D.r := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨hl,hh⟩:=mem_Icc.mp hr
  have hha:=D.hHa;have hA:=D.han;have hH:=D.hH;have hR:=D.hr'
  have h0:0<r:=by omega
  have hnat1:t+r≤2*(D.a+D.H):=by omega
  have hnat2:D.a+t≤r+D.H+j:=by omega
  have hx : d≤D.a := by omega
  have t4:(t:ℝ)≤4*(D.H:ℝ):=by exact_mod_cast ht4
  have t2:(t:ℝ)+r≤2*((D.a:ℝ)+D.H):=by exact_mod_cast hnat1
  have t3:(D.a:ℝ)+t≤r+D.H+j:=by exact_mod_cast hnat2
  have dn:(0:ℝ)≤d:=Nat.cast_nonneg _
  have en:(0:ℝ)≤e:=Nat.cast_nonneg _
  constructor
  · refine scale_child ψ hη hη' hbdd _ _ _ _ d t (2*d) (2*d) (by positivity) le_rfl le_rfl
      D.hH (by omega) (by omega) h0 ?_ ds hds f b hf hb ?_
    · unfold DSWWeak.tauR
      rw [Nat.cast_sub hx,Nat.cast_add]
      exact le_min (by linarith) (le_min (by linarith) ((show (t:ℝ)-2*d≤r+D.H-((D.a:ℝ)-d)+(j+e) by linarith).trans (le_max_right _ _)))
    · intro h
      exact (hweak _ _ D.hH (by omega) (by omega) ds hds f b hf hb).2.2 _ _ (Or.inr (Or.inl h))
  · intro hdh
    refine scale_child ψ hη hη' hbdd _ _ _ _ d t (4*d) (6*d) (by positivity) (by linarith) (by linarith)
      (by omega) (by omega) (by omega) h0 ?_ ds hds f b hf hb ?_
    · unfold DSWWeak.tauR
      rw [Nat.cast_sub hx,Nat.cast_sub hdh.le,Nat.cast_add]
      exact le_min (by linarith) (le_min (by linarith)
        ((show (t:ℝ)-4*d≤r+((D.H:ℝ)-d)-((D.a:ℝ)-d)+(j+e) by linarith).trans (le_max_right _ _)))
    · intro h
      exact (hweak _ _ (by omega) (by omega) (by omega) ds hds f b hf hb).2.2 _ _ (Or.inr (Or.inl h))
end DSWStrong
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShortDegreeAggregate
namespace BreachPort
section
-- ShortDegreeAggregate
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWSharedEnd
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def oneMark (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) (P:K[X]) : ℝ :=
  (∑ x∈Seat6Conclude.sample K r j, ‖Score4DSW.markedRow ψ f b a H d ds P x.1 x.2.1 x.2.2‖^4) /
    (Fintype.card K:ℝ)^(4*(a+H)+r+j)

theorem degree_from_per_prime (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ)
    (s Z:ℝ) (hZ:0≤Z) (hh:∀ P ∈ primes K d,
      (Fintype.card K:ℝ)^(s+2*d)*oneMark ψ f b a H d r j ds P ≤ Z) :
    (Fintype.card K:ℝ)^s*degreeMoment ψ f b a H d r j ds ≤ Z := by
  classical
  let q:ℝ:=Fintype.card K
  let p:=primes K d
  let S:=Seat6Conclude.sample K r j
  let m:=(4*(a+H)+r+j)
  let w:=fun (x:K[X]×K[X]×K[X]) (P:K[X]) => Score4DSW.markedRow ψ f b a H d ds P x.1 x.2.1 x.2.2
  let Y:=fun P=>oneMark ψ f b a H d r j ds P
  have hq:1<q:=by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp:0<q:=zero_lt_one.trans hq
  have shape : degreeMoment ψ f b a H d r j ds ≤ p.card*∑ P∈p,Y P := by
    have z:= Score4DSW.short_mark_card S p (fun _=>1) w (fun _ _ => zero_le_one)
    simp only [Score4DSW.avg,one_mul] at z
    rw [sum_comm (s:=S) (t:=p)] at z
    change (∑ x∈S,(∑ P∈p,‖w x P‖^2)^2)/q^m ≤ _
    refine (div_le_div_of_nonneg_right z (pow_nonneg hp.le _)).trans_eq ?_
    unfold Y oneMark
    rw [mul_div_assoc,Finset.sum_div]
  have card : (p.card:ℝ)≤q^d := by
    dsimp [p,primes,q]
    exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (Mi.cardM K d)
  have hcard : (p.card:ℝ)^2 ≤ q^((2:ℝ)*d) := by
    have eq:q^((2:ℝ)*d)=(q^d)^2 := by rw [mul_comm,Real.rpow_mul hp.le,Real.rpow_natCast];norm_num
    rw [eq]; gcongr
  have per (P:K[X]) (hP:P∈p):q^s*Y P≤Z/q^((2:ℝ)*d) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
    calc q^s*Y P*q^((2:ℝ)*d) = q^(s+2*d)*Y P := by rw [Real.rpow_add hp];ring
         _ ≤ Z := hh P hP
  have z:=sum_le_sum (s:=p) per
  simp only [sum_const,nsmul_eq_mul] at z
  calc q^s*degreeMoment ψ f b a H d r j ds ≤ q^s*(p.card*∑ P∈p,Y P) := mul_le_mul_of_nonneg_left shape (Real.rpow_nonneg hp.le _)
       _ = p.card*(∑P∈p,q^s*Y P) := by rw [←Finset.mul_sum];ring
       _ ≤ p.card*(p.card*(Z/q^((2:ℝ)*d))) := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)
       _ = (p.card:ℝ)^2*Z / q^((2:ℝ)*d) := by ring
       _ ≤ Z := (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr (by rw [mul_comm Z];gcongr)

theorem child_budget_combine (q s U A B : ℝ) (d H : ℕ) (hq:0<q) (hU:0≤U)
    (h1:q^(s-2*d)*A≤U) (h2:d<H→q^(s-6*d)*B≤U) :
    q^(s+2*d)*(8*(A/q^(4*d)+(if d<H then B/q^(8*d) else 0))) ≤ 16*U := by
  have exp (l:ℕ) (x:ℝ) : q^(s+2*d)*(x/q^(l*d)) = q^(s+(2-(l:ℝ))*d)*x := by
    rw [show q^(l*d) = q^((l:ℝ)*d) by rw [←Nat.cast_mul,Real.rpow_natCast]]
    rw [div_eq_mul_inv,←Real.rpow_neg hq.le]
    calc _ = (q^(s+2*d)*q^(-((l:ℝ)*d)))*x := by ring
         _ = _ := by rw [←Real.rpow_add hq];congr 2;ring
  have a:=exp 4 A
  have b:=exp 8 B
  norm_num at a b
  ring_nf at a b
  by_cases h:d<H
  · rw [if_pos h]
    have hx:q^(s+2*d)*(A/q^(4*d))≤U := by convert! h1 using 1 <;> first | exact a | (rw [←a];ring_nf) | (convert! a using 1 <;> ring_nf)
    have hy:q^(s+2*d)*(B/q^(8*d))≤U := by convert! h2 h using 1 <;> first | exact b | (rw [←b];ring_nf) | (convert! b using 1 <;> ring_nf)
    nlinarith only [hx,hy]
  · rw [if_neg h,add_zero]
    have hx:q^(s+2*d)*(A/q^(4*d))≤U := by convert! h1 using 1 <;> first | exact a | (convert! a using 1 <;> ring_nf)
    nlinarith only [hx,hU]
end DSWSharedEnd
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShortDegreeBudget
namespace BreachPort
section
-- ShortDegreeBudget
open Finset Polynomial Filter DSWStrong
open scoped Classical Topology
noncomputable section
namespace DSWSharedEnd
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem short_degree_from_mark_reindex (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ:ℝ) (hκ:0<κ)
    (mark : ∀(F:K[X]→ℂ) (b:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) (P:K[X]),
      P∈primes K d → 0<d → 0<H → H+d≤a → (∀p,‖F p‖≤1) →
      let q:ℝ:=Fintype.card K
      let f := Seat6SliceWeights.mask P F
      let ds' := ds - Seat6PrimitiveRow.dt P
      oneMark ψ F b a H d r j ds P ≤
        8*(DSWMain.K4 ψ f b (a-d) H ds' r j/q^(4*d) +
          (if d<H then DSWMain.K4 ψ f b (a-d) (H-d) ds' r j/q^(8*d) else 0))) :
    degreeBound false ψ κ := by
  intro η hη hη' δ hδ
  let q:ℝ:=Fintype.card K
  have hq:1<q:=by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have qp:0<q:=zero_lt_one.trans hq
  have e:0<δ/2:=by positivity
  obtain ⟨N,hN⟩:=short_children ψ hadd hnorm hne κ η (δ/2) hκ hη hη' e
  obtain ⟨B,hB⟩:=values_bdd ψ hadd hnorm hne κ η hκ hη hη'
  obtain ⟨T,hT⟩:=eventually_atTop.mp (DSWWeak.linear_cost q (δ/2) hq e)
  refine ⟨max (max N B) (max T 2),?_⟩
  intro n hn D t q0 hsum hjD j hj0 hj r hr k hk d hd hs F hf
  have nn:N≤n:=(le_max_left ..).trans ((le_max_left ..).trans hn)
  have nb:B≤n:=(le_max_right ..).trans ((le_max_left ..).trans hn)
  have nt:T≤n:=(le_max_left ..).trans ((le_max_right ..).trans hn)
  have n2:2≤n:=(le_max_right ..).trans ((le_max_right ..).trans hn)
  have hs':d≤D.a-D.H:=by simpa using hs
  let m:=Mstar ψ κ η n
  let U:=q^((δ/2)*n)+q^(-2*η*d)*m
  let Z:=q^(-(2*η*κ)*(n:ℝ))*m
  have hm:0≤ m:=zero_le_one.trans (one_le_M (hB n nb))
  have hZ:0≤Z:=mul_nonneg (Real.rpow_nonneg qp.le _) hm
  have hU:0≤U:=add_nonneg (Real.rpow_nonneg qp.le _) (mul_nonneg (Real.rpow_nonneg qp.le _) hm)
  have rough:=D.hd d hd
  have small:(0:ℝ)<d:=lt_trans (mul_pos hκ (by exact_mod_cast (show 0<n by omega))) rough
  have hdp:0<d:=by exact_mod_cast small
  have hshort:D.H+d≤D.a:=by have h:=D.hHa;omega
  let s:=(1-η)*(t:ℝ)
  have z : q^s*degreeMoment ψ F D.b D.a D.H d r (j+k) D.ds ≤ 16*U := by
    apply degree_from_per_prime _ _ _ _ _ _ _ _ _ s (16*U) (mul_nonneg (by norm_num) hU)
    intro P hP
    let f' := Seat6SliceWeights.mask P F
    let ds' := D.ds - Seat6PrimitiveRow.dt P
    have hds:∀l∈ds',κ*(n:ℝ)<(l:ℝ):=fun l hl=>D.hd l (Multiset.mem_of_le (Multiset.sub_le_self _ _) hl)
    have bnds:= hN n nn D j r d k hj hr hs' ds' hds f' D.b (Seat6SliceWeights.maskedBound P F hf) D.hb
    have first:=mark F D.b D.a D.H d r (j+k) D.ds P hP hdp D.hH hshort hf
    exact (mul_le_mul_of_nonneg_left first (Real.rpow_nonneg qp.le _)).trans
      (child_budget_combine q s U _ _ d D.H qp hU bnds.1 bnds.2)
  have e1 : q^(-2*η*d)*m ≤ Z := by
    apply mul_le_mul_of_nonneg_right _ hm
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    nlinarith [mul_lt_mul_of_pos_left rough hη]
  have hE:1≤q^((δ/2)*(n:ℝ)):=Real.one_le_rpow hq.le (by positivity)
  have u1:U ≤ q^((δ/2)*(n:ℝ))*(1+Z) := by
    dsimp[U]
    nlinarith [mul_le_mul_of_nonneg_right hE hZ]
  have h16:(16:ℝ)≤q^((δ/2)*(n:ℝ)):=by
    have h:=hT n nt
    have nn2:(2:ℝ)≤n:=by exact_mod_cast n2
    push_cast at h;linarith
  calc _ ≤ 16*U := z
       _ ≤ q^((δ/2)*(n:ℝ))*(q^((δ/2)*(n:ℝ))*(1+Z)) := mul_le_mul h16 u1 hU (Real.rpow_nonneg qp.le _)
       _ = _ := by rw [←mul_assoc,←Real.rpow_add qp,show δ/2*(n:ℝ)+δ/2*n=δ*n by ring]
end DSWSharedEnd
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShortRow4
namespace BreachPort
section
-- ShortRow4
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak Seat6PrimitiveRow

theorem inverse_prod_congr {K:Type} [Field K] [Fintype K] [DecidableEq K]
    (P B c:K[X]) (hP:IsCoprime P c) (hB:IsCoprime B c) :
    c∣invC (P*B) c - invC P c * invC B c := by
  apply (hP.mul_left hB).symm.dvd_of_dvd_mul_left
  obtain ⟨a,ha⟩:= invC_ok (hP.mul_left hB)
  obtain ⟨p,hp⟩:= invC_ok hP
  obtain ⟨b,hb⟩:= invC_ok hB
  exact ⟨a-(B*invC B c)*p-b,by linear_combination ha-(B*invC B c)*hp-hb⟩

variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem shift_phase (ψ:K→ℂ) (P B c w t:K[X]) (hP:IsCoprime P c) (hB:IsCoprime B c) :
    Mi.E ψ c (w*t*invC (P*B) c) = Mi.E ψ c (((w*invC P c) % c)*t*invC B c) := by
  obtain ⟨a,ha⟩:=inverse_prod_congr P B c hP hB
  obtain ⟨b,hb⟩:=Seat6ReducedResidue.remainder_diff (w*invC P c) c
  unfold Mi.E
  congr 3
  apply Polynomial.mod_eq_of_dvd_sub
  exact ⟨w*t*a+t*invC B c*b,by linear_combination w*t*ha+t*invC B c*hb⟩




theorem short_term (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
    (P B c t u w:K[X]) (hP:P.Monic) (hpd:P.natDegree=d) (hB:B.Monic)
    (hBd:B.natDegree=a-d) (hc:c.Monic) (hcd:c.natDegree=r) (hd:0<d) (hH:0<H)
    (hshort:H+d≤a) (ht:t.natDegree<H) :
    term ψ f β a H r ds u c w (P*B) t =
    if Squarefree P ∧ dt P≤ds ∧ IsCoprime P c then
      W f P * term ψ (Seat6SliceWeights.mask P f) β (a-d) H r (ds-dt P)
        ((X^d*u)/P) c ((w*invC P c) % c) B t else 0 := by
  have hdt : dt (P*B)= dt P+dt B := by simp only [dt,normalizedFactors_mul hP.ne_zero hB.ne_zero,Multiset.map_add]
  have hdti : dt (P*B)=ds ↔ dt P≤ds ∧ dt B=ds-dt P := by
    rw [hdt];constructor
    · rintro rfl;exact ⟨le_add_of_nonneg_right zero_le,(add_tsub_cancel_left _ _).symm⟩
    · rintro ⟨h,h'⟩;rw [h',add_tsub_cancel_of_le h]
  have hsq : Squarefree (P*B) ↔ IsRelPrime B P ∧ Squarefree P ∧ Squarefree B := by
    rw [squarefree_mul_iff,@isRelPrime_comm _ _ P B]
  have hwt : W f (P*B)=W f P*W f B := Seat6GcdRow.common_squarefree_weight f P B hP.ne_zero hB.ne_zero
  have hmask : W (Seat6SliceWeights.mask P f) B = if IsRelPrime B P then W f B else 0 :=
    Seat6MaskContext.maskWeight P B f hB.ne_zero
  have hinfty:=short_quotient_phase ψ P B u t hP hB hpd hBd hd hH hshort ht
  unfold term
  simp only [inverse_selection _ c r hc hcd, IsCoprime.mul_left_iff, hsq,hdti,hwt,hmask,hinfty]
  by_cases p:IsCoprime P c
  · by_cases b:IsCoprime B c
    · have z:=shift_phase ψ P B c w t p b
      simp only [p,b,and_self,ite_true,z]
      by_cases rel:IsRelPrime B P <;> by_cases sp:Squarefree P <;> by_cases sb:Squarefree B <;>
        by_cases dp:dt P≤ds <;> by_cases dtb:dt B=ds-dt P <;> simp [rel,sp,sb,dp,dtb,mul_assoc]
    · simp [b,p]
  · simp [p]

end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShortSplit4
namespace BreachPort
section
-- ShortSplit4
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak Seat6PrimitiveRow
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def markWeight (P c:K[X]) (f:K[X]→ℂ) (ds:Multiset ℕ) :=
  if Squarefree P ∧ dt P ≤ ds ∧ IsCoprime P c then W f P else 0
theorem mask_vanish (P B:K[X]) (hB:B≠0) (hn:¬IsCoprime P B)
    (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w t:K[X]) :
    term ψ (Seat6SliceWeights.mask P f) β a H r ds u c w B t=0 := by
  have hz : ¬IsRelPrime B P := fun h=>hn h.isCoprime.symm
  have e : W (Seat6SliceWeights.mask P f) B=0 := by
    unfold W;rw [Seat6MaskContext.maskWeight P B f hB,if_neg hz]
  unfold term;simp [e]

theorem marked_term_sum (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r:ℕ)
   (ds:Multiset ℕ) (P u c w:K[X]) (hc:c∈Mi.M K r) :
   markedRow ψ f β a H d ds P u c w =
     ∑ B∈Mi.M K (a-d), ∑ t∈(Mi.V K H).erase 0,
       if IsCoprime t (P*B) then term ψ f β a H r ds u c w (P*B) t else 0 := by
  unfold markedRow
  rw [sum_product]
  apply sum_congr rfl;intro B _
  let g:=fun (t:K[X])=>wtA f β H ds (P*B,t)*rowphase ψ (X^(a-H)) u c w (P*B,t)
  have e:=Finset.sum_erase_add (Mi.V K H) g (Mi.memV.mpr (show (0:K[X]).degree<H by simp))
  have hz:g 0=0 := by simp [g,wtA]
  rw [hz,add_zero] at e
  rw [←e]
  apply sum_congr rfl;intro t ht
  simp only [g,wtA,rowphase,rowweight,term,(mem_erase.mp ht).1,ite_false,inverse_selection _ c r (Mi.miff.mp hc).1 (Mi.miff.mp hc).2]
  by_cases ht':IsCoprime t (P*B) <;> by_cases hA:Squarefree (P*B) ∧ dt (P*B)=ds <;> by_cases hM:IsCoprime (P*B) c <;> simp [ht',hA,hM,mul_assoc]

theorem short_fixed (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
    (P B c u w:K[X]) (hP:P.Monic) (hi:Irreducible P) (hpd:P.natDegree=d) (hB:B.Monic)
    (hBd:B.natDegree=a-d) (hc:c.Monic) (hcd:c.natDegree=r) (hd:0<d) (hH:0<H) (hshort:H+d≤a) :
    (∑ t∈(Mi.V K H).erase 0, if IsCoprime t (P*B) then term ψ f β a H r ds u c w (P*B) t else 0) =
      markWeight P c f ds*((∑ t∈(Mi.V K H).erase 0,if IsCoprime t B then
        term ψ (Seat6SliceWeights.mask P f) β (a-d) H r (ds-dt P)
        ((X^d*u)/P) c ((w*invC P c) % c) B t else 0) -
        (if d<H then ∑ s∈(Mi.V K (H-d)).erase 0,if IsCoprime s B then
        term ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) r (ds-dt P) u c w B s else 0 else 0)) := by
  classical
  let T:=(Mi.V K H).erase 0
  let F:=fun t=>if IsCoprime t B then term ψ f β a H r ds u c w (P*B) t else 0
  let F₁:=fun t=>if IsCoprime t B then term ψ (Seat6SliceWeights.mask P f) β (a-d) H r (ds-dt P) ((X^d*u)/P) c ((w*invC P c) % c) B t else 0
  let F₂:=fun t=>if IsCoprime t B then term ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) r (ds-dt P) u c w B t else 0
  let m:=markWeight P c f ds
  have split₀ : (∑ t∈T,if IsCoprime t (P*B) then term ψ f β a H r ds u c w (P*B) t else 0) =
      (∑ t∈T,F t)-(∑ t∈T.filter (fun t=>P∣t),F t) := by
    rw [sum_filter,←sum_sub_distrib]
    apply sum_congr rfl;intro t _
    have h : IsCoprime t P ↔ ¬P∣t := isCoprime_comm.trans hi.coprime_iff_not_dvd
    simp only [IsCoprime.mul_right_iff,h,F]
    by_cases e:P∣t <;> by_cases b:IsCoprime t B <;> simp [e,b]
  have one : (∑t∈T,F t)=m*∑t∈T,F₁ t := by
    rw [mul_sum];apply sum_congr rfl;intro t ht
    have ht' := (natDegree_lt_iff_degree_lt (mem_erase.mp ht).1).mpr (Mi.memV.mp (mem_erase.mp ht).2)
    dsimp only [F,F₁]
    by_cases tb:IsCoprime t B
    · rw [if_pos tb,if_pos tb,short_term ψ f β a H d r ds P B c t u w hP hpd hB hBd hc hcd hd hH hshort ht']
      dsimp [m,markWeight];split_ifs <;> simp
    · simp [tb]
  have two : (∑t∈T.filter (fun t=>P∣t),F t) =
     m*(if d<H then ∑s∈(Mi.V K (H-d)).erase 0,F₂ s else 0) := by
    by_cases hdH:d<H
    · rw [if_pos hdH,←Seat6MarkedDivisors.window_reindex P hP.ne_zero H F,hpd,mul_sum]
      apply sum_congr rfl;intro s hs
      have hs' := (natDegree_lt_iff_degree_lt (mem_erase.mp hs).1).mpr (Mi.memV.mp (mem_erase.mp hs).2)
      dsimp only [F,F₂]
      rw [IsCoprime.mul_left_iff,term_descent ψ f β a H d r ds u c w P B s hP hpd hB hc hcd hdH (by omega) hs']
      by_cases hBC:IsCoprime P B
      · by_cases hsc:IsCoprime s B <;> dsimp [m,markWeight] <;> split_ifs <;> simp_all
      · rw [if_neg (by tauto : ¬(IsCoprime P B ∧ IsCoprime s B))]
        simp [mask_vanish P B hB.ne_zero hBC]
    · rw [if_neg hdH, mul_zero,Seat6MarkedDivisors.window_empty P hP.ne_zero H (by omega)]
      simp
  rw [split₀,one,two,mul_sub]

theorem short_row (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
    (P c u w:K[X]) (hP:P.Monic) (hi:Irreducible P) (hpd:P.natDegree=d)
    (hc:c∈Mi.M K r) (hd:0<d) (hH:0<H) (hshort:H+d≤a) :
    markedRow ψ f β a H d ds P u c w =
    markWeight P c f ds * (Seat6ExactRow.prim ψ (Seat6SliceWeights.mask P f) β (a-d) H r (ds-dt P)
      ((X^d*u)/P) c ((w*invC P c) % c) -
      (if d<H then Seat6ExactRow.prim ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) r (ds-dt P) u c w else 0)) := by
  rw [marked_term_sum ψ f β a H d r ds P u c w hc]
  unfold Seat6ExactRow.prim
  rw [mul_sub]
  rw [mul_sum]
  split_ifs with h
  · rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro B hB
    simpa only [h,if_true,mul_sub] using short_fixed ψ f β a H d r ds P B c u w hP hi hpd (Mi.miff.mp hB).1 (Mi.miff.mp hB).2 (Mi.miff.mp hc).1 (Mi.miff.mp hc).2 hd hH hshort
  · rw [mul_zero,sub_zero];apply sum_congr rfl;intro B hB
    simpa only [h,if_false,sub_zero] using short_fixed ψ f β a H d r ds P B c u w hP hi hpd (Mi.miff.mp hB).1 (Mi.miff.mp hB).2 (Mi.miff.mp hc).1 (Mi.miff.mp hc).2 hd hH hshort
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShortBij4
namespace BreachPort
section
-- ShortBij4

open Polynomial

theorem Score4DSW.short_bijection : (by
  classical
  exact ∀ (K : Type) [Field K] (P : Polynomial K) (d j : ℕ),
    P.Monic → P.natDegree = d →
    let W := {f : Polynomial K | f = 0 ∨ f.natDegree < j}
    Set.BijOn (fun f : Polynomial K => ((Polynomial.X : Polynomial K) ^ d * f) / P) W W) := by
  intro K _ P d j hP hd W
  have key (A B : K[X]) (ha : A.Monic) (hb : B.Monic) (he : A.natDegree = B.natDegree) :
      Set.MapsTo (fun f => A * f / B) W W ∧
      ∀ f : K[X], B * (A * f / B) / A = f := by
    constructor
    · intro f hf
      rcases hf with rfl | hf
      · left
        simp
      right
      change (A * f / B).natDegree < j
      rw [← divByMonic_eq_div _ hb, natDegree_divByMonic _ hb]
      have := natDegree_mul_le (p := A) (q := f)
      omega
    · intro f
      rw [← divByMonic_eq_div _ hb, ← divByMonic_eq_div _ ha]
      refine (div_modByMonic_unique f (-(Polynomial.modByMonic (A * f) B)) ha ⟨?_, ?_⟩).1
      · exact neg_add_eq_iff_eq_add.mpr (modByMonic_add_div (A * f) B).symm
      · rw [degree_neg, degree_eq_natDegree ha.ne_zero, he, ← degree_eq_natDegree hb.ne_zero]
        exact degree_modByMonic_lt _ hb
  obtain ⟨a,b⟩ := key (X ^ d) P (monic_X_pow d) hP ((natDegree_X_pow d).trans hd.symm)
  obtain ⟨c,e⟩ := key P (X ^ d) hP (monic_X_pow d) (hd.trans (natDegree_X_pow d).symm)
  exact Set.InvOn.bijOn ⟨fun f _ => b f, fun f _ => e f⟩ a c

end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShortPerm4
namespace BreachPort
section
-- ShortPerm4
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak Seat6PrimitiveRow
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem sum_quotient {β:Type*} [AddCommMonoid β] (P:K[X]) (d j:ℕ)
   (hP:P.Monic) (hpd:P.natDegree=d) (F:K[X]→β) :
   ∑ u∈Mi.V K j,F ((X^d*u)/P) = ∑ u∈Mi.V K j,F u := by
  classical
  have he : (Mi.V K j:Set K[X])={v:K[X]|v=0∨v.natDegree<j} := by
    ext p
    change p∈Mi.V K j ↔ p=0 ∨ p.natDegree<j
    rw [Mi.memV]
    by_cases hz:p=0
    · simp [hz]
    · simp [hz,natDegree_lt_iff_degree_lt hz]
  have hb:= short_bijection K P d j hP hpd
  change Set.BijOn _ {v:K[X]|v=0∨v.natDegree<j} {v:K[X]|v=0∨v.natDegree<j} at hb
  rw [←he] at hb
  apply Finset.sum_bij (fun u _=>(X^d*u)/P)
  · exact fun _ h=>hb.1 h
  · exact fun i hi l hl e=>hb.2.1 hi hl e
  · intro w hw;obtain ⟨z,hz,e⟩ := hb.2.2 hw;exact ⟨z,hz,e⟩
  · intros;rfl

theorem sum_mark_w {β:Type*} [AddCommMonoid β] (P c:K[X]) (r:ℕ)
   (hc:c∈Mi.M K r) (hp:IsCoprime P c) (F:K[X]→β) :
   ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c), F ((w*invC P c) % c) =
   ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c), F w := by
  classical
  obtain ⟨hm,hd⟩:=Mi.miff.mp hc
  have hdeg:c.degree=(r:WithBot ℕ):=(degree_eq_natDegree hm.ne_zero).trans (by rw [hd])
  have hi:=invC_ok hp
  have hinv:IsCoprime (invC P c) c := by
    obtain ⟨x,hx⟩:=hi;exact ⟨P,-x,by linear_combination hx⟩
  have mem (b w:K[X]) (hb:IsCoprime b c) (hw:w∈(Mi.V K r).filter (fun w=>IsCoprime w c)) :
    (b*w) % c∈(Mi.V K r).filter (fun w=>IsCoprime w c) := by
    refine mem_filter.mpr ⟨Mi.memV.mpr ((degree_mod_lt _ hm.ne_zero).trans_eq hdeg),?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    simpa using hb.mul_left (mem_filter.mp hw).2
  have low (w:K[X]) (hw:w∈(Mi.V K r).filter (fun w=>IsCoprime w c)) :
    w.degree<c.degree := by rw [hdeg];exact Mi.memV.mp (mem_filter.mp hw).1
  refine sum_bij' (fun w _=>(invC P c*w) % c) (fun w _=>(P*w) % c) (fun w h=>mem _ _ hinv h) (fun w h=>mem _ _ hp h) ?_ ?_ ?_
  · intro w h;exact Seat6ReducedResidue.mul_rem_cancel P (invC P c) w c hm.ne_zero (low w h) hi
  · intro w h;exact Seat6ReducedResidue.mul_rem_cancel (invC P c) P w c hm.ne_zero (low w h) (by rwa [mul_comm (invC P c) P])
  · intro w _;rw [mul_comm w (invC P c)]

theorem two_four (x y:ℂ) : ‖x-y‖^4 ≤ 8*(‖x‖^4+‖y‖^4) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (‖x‖-‖y‖)) (show 0≤7*‖x‖^2+10*‖x‖*‖y‖+7*‖y‖^2 by positivity)]
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShortMoment4
namespace BreachPort
section
-- ShortMoment4
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak Seat6PrimitiveRow
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def avgSum (r j:ℕ) (F:K[X]→K[X]→K[X]→ℝ) : ℝ :=
  ∑ u∈Mi.V K j,∑ c∈Mi.M K r,∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),F u c w
lemma sample_sum (r j:ℕ) (F:K[X]→K[X]→K[X]→ℝ) :
  (∑ x∈Seat6Conclude.sample K r j,F x.1 x.2.1 x.2.2) = avgSum r j F := by
  simp only [Seat6Conclude.sample,avgSum,sum_product,sum_filter]
lemma shift_sample_le (P:K[X]) (d r j:ℕ) (hP:P.Monic) (hpd:P.natDegree=d)
    (F:K[X]→K[X]→K[X]→ℝ) (hf:∀u c w,0≤F u c w) :
    avgSum r j (fun u c w=>if IsCoprime P c then F ((X^d*u)/P) c ((w*invC P c) % c) else 0) ≤
    avgSum r j F := by
  unfold avgSum
  rw [←sum_quotient P d j hP hpd (fun u=>∑ c∈Mi.M K r,∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),F u c w)]
  apply sum_le_sum;intro u _
  apply sum_le_sum;intro c hc
  by_cases h:IsCoprime P c
  · simpa only [h,if_true] using (sum_mark_w P c r hc h (F ((X^d*u)/P) c)).le
  · simp only [h,if_false,sum_const_zero];exact sum_nonneg fun w _=>hf _ _ _
lemma avg_add (r j:ℕ) (F G:K[X]→K[X]→K[X]→ℝ) :
    avgSum r j (fun u c w=>8*(F u c w+G u c w))=8*(avgSum r j F+avgSum r j G) := by
  simp only [avgSum,mul_sum,sum_add_distrib,mul_add]
set_option maxHeartbeats 900000 in
lemma short_P_moment (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ)
   (P:K[X]) (hf:∀z, ‖f z‖≤1) (hP:P.Monic) (hi:Irreducible P) (hpd:P.natDegree=d)
   (hd:0<d) (hH:0<H) (hshort:H+d≤a) :
    (∑x∈Seat6Conclude.sample K r j,‖markedRow ψ f β a H d ds P x.1 x.2.1 x.2.2‖^4) /
    (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤
    8*(DSWMain.K4 ψ (Seat6SliceWeights.mask P f) β (a-d) H (ds-dt P) r j / (Fintype.card K:ℝ)^(4*d) +
      if d<H then DSWMain.K4 ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) (ds-dt P) r j / (Fintype.card K:ℝ)^(8*d) else 0) := by
  classical
  let R:=fun h=>Seat6ExactRow.prim ψ (Seat6SliceWeights.mask P f) β (a-d) h r (ds-dt P)
  let F:=fun u c w=>‖R H u c w‖^4
  let G:=fun u c w=>‖R (H-d) u c w‖^4
  let S:=fun u c w=>if IsCoprime P c then F ((X^d*u)/P) c ((w*invC P c) % c) else 0
  let T:=fun u c w=>if d<H then G u c w else 0
  let L:=fun u c w=>‖markedRow ψ f β a H d ds P u c w‖^4
  let q:ℝ:=Fintype.card K
  let D:=q^(4*(a+H)+r+j)
  have hq:0<q:=by dsimp [q];exact_mod_cast Fintype.card_pos
  have hD:0<D:=pow_pos hq _
  have hsl:=shift_sample_le P d r j hP hpd F (fun _ _ _=>by dsimp [F];positivity)
  change avgSum r j S≤avgSum r j F at hsl
  have hpw (u c w:K[X]) (hc:c∈Mi.M K r) : L u c w ≤ 8*(S u c w + T u c w) := by
    unfold L
    rw [short_row ψ f β a H d r ds P c u w hP hi hpd hc hd hH hshort]
    change ‖markWeight P c f ds*(R H ((X^d*u)/P) c ((w*invC P c) % c) - (if d<H then R (H-d) u c w else 0))‖^4 ≤ _
    by_cases hpc:IsCoprime P c
    · have hm : ‖markWeight P c f ds‖≤1 := by
        unfold markWeight;split_ifs
        · exact Seat6Terminal.coef_bound f hf P
        · simp
      rw [norm_mul]
      refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) hm) 4).trans ?_
      refine (two_four _ _).trans_eq ?_
      by_cases h:d<H <;> simp [S,F,T,G,hpc,h]
    · simp [markWeight,hpc,S]
      by_cases h:d<H <;> simp [T,G,h]
  have main : avgSum r j L≤8*(avgSum r j F+avgSum r j T) := by
    calc
      _ ≤ avgSum r j (fun u c w=>8*(S u c w+T u c w)) :=
        sum_le_sum fun u _=>sum_le_sum fun c hc=>sum_le_sum fun w _=>hpw u c w hc
      _ = 8*(avgSum r j S+avgSum r j T) := avg_add r j S T
      _ ≤ _ := by linarith
  have h1 : D=q^(4*((a-d)+H)+r+j)*q^(4*d) := by dsimp [D];rw [←pow_add];congr 1;omega
  have one : avgSum r j F / D=DSWMain.K4 ψ (Seat6SliceWeights.mask P f) β (a-d) H (ds-dt P) r j / q^(4*d) := by
    unfold DSWMain.K4
    rw [div_div,h1];rfl
  have two : avgSum r j T / D = if d<H then DSWMain.K4 ψ (Seat6SliceWeights.mask P f) β (a-d) (H-d) (ds-dt P) r j / q^(8*d) else 0 := by
    by_cases h:d<H
    · have h2 : D=q^(4*((a-d)+(H-d))+r+j)*q^(8*d) := by dsimp [D];rw [←pow_add];congr 1;omega
      rw [if_pos h];unfold DSWMain.K4;rw [div_div,h2]
      simp only [T,h,if_true,G,R,avgSum,q]
    · simp [T,h,avgSum]
  change (∑x∈Seat6Conclude.sample K r j,L x.1 x.2.1 x.2.2)/D≤_
  rw [sample_sum,←one,←two]
  calc
    _ ≤ (8*(avgSum r j F+avgSum r j T))/D := (div_le_div_iff_of_pos_right hD).mpr main
    _ = _ := by ring
end Score4DSW
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ShortCertified
namespace BreachPort
section
-- ShortCertified
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWSharedEnd
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem short_degree (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ:ℝ) (hκ:0<κ) :
    degreeBound false ψ κ := by
  apply short_degree_from_mark_reindex ψ hadd hnorm hne κ hκ
  intro F b a H d r j ds P hP hd hH hshort hf
  obtain ⟨hmon,hi⟩:=Finset.mem_filter.mp hP
  obtain ⟨hm,hpd⟩:=Mi.miff.mp hmon
  exact Score4DSW.short_P_moment ψ F b a H d r j ds P hf hm hi hpd hd hH hshort
end DSWSharedEnd
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedOuter5
namespace BreachPort
section
-- SharedOuter5
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 5500000 in
theorem sel_nonneg(m:ℕ):0≤selectorCost m:=by dsimp[selectorCost];positivity
set_option maxHeartbeats 5500000 in
theorem sel_mono {m k:ℕ} (hk:m≤k):selectorCost m≤selectorCost k:=by
  unfold selectorCost
  have hm5 : (5:ℝ)^(4*m) ≤ 5^(4*k):=pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 4 hk)
  have hm24 : 6*(24*(m:ℝ)+1) ≤ 6*(24*(k:ℝ)+1):=by gcongr
  have hmmax : ((max 1 m:ℕ):ℝ) ≤ (max 1 k:ℕ):=by exact_mod_cast max_le_max_left 1 hk
  exact mul_le_mul (mul_le_mul hm24 hm5 (by positivity) (by positivity)) hmmax (by positivity) (by positivity)
set_option maxHeartbeats 5500000 in
theorem selector_growth (q κ δ:ℝ) (hq:1<q) (hκ:0<κ) (hδ:0<δ):
  ∃N:ℕ,∀n≥N,∀ds:Multiset ℕ,ds.sum≤n→(∀d∈ds,κ*(n:ℝ)<(d:ℝ))→
    2*(4*(n:ℝ)+1)*selectorCost ds.card≤q^(δ*(n:ℝ)) := by
  obtain ⟨m,hm⟩:=exists_nat_ge (1/κ)
  have hm1:1≤κ*(m:ℝ):=by simpa [mul_comm] using (div_le_iff₀ hκ).mp hm
  obtain ⟨A,hA⟩:=exists_nat_ge (10*selectorCost m)
  obtain ⟨B,hB⟩:=Seat6Normalize.cost_eventually hq hδ
  refine ⟨max A B+1,?_⟩
  intro n hn ds hsum hd
  have hn0:1≤n:=by omega
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn0
  have hc:=sel_mono (length_bound ds κ n m hn0 hκ hm1 hd hsum)
  have hcc:10*selectorCost m≤n:=le_trans hA (by exact_mod_cast (show A≤n by omega))
  apply le_trans _ (hB n (by omega))
  calc
   _ ≤ 2*(4*(n:ℝ)+1)*selectorCost m :=mul_le_mul_of_nonneg_left hc (by positivity)
   _ ≤ (n:ℝ)^2 :=by nlinarith [mul_le_mul_of_nonneg_left hcc (Nat.cast_nonneg n : 0≤(n:ℝ)),
                                    mul_nonneg (sub_nonneg.mpr hn1) (sel_nonneg m)]
   _ ≤ _ :=pow_le_pow_right₀ hn1 (by decide)
set_option maxHeartbeats 5500000 in
theorem shared_of_selector (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (κ:ℝ) (hκ:0<κ) (hs:selector ψ) :
    ShellBound (fun x=>¬DSWSharedReal.pairwise x) ψ κ := by
  intro η hη hη' δ hδ
  let q:ℝ:=Fintype.card K
  have hq1:1<q:=by dsimp[q];exact_mod_cast Fintype.one_lt_card (α:=K)
  have q0:0<q:=zero_lt_one.trans hq1
  obtain ⟨A,hA⟩:=mixed_in_window ψ ha hn hne κ hκ (short_degree ψ ha hn hne κ hκ)
    (Seat6Long.long_degreeBound ψ ha hn hne κ hκ) η (δ/2) hη hη' (by positivity)
  obtain ⟨B,hB⟩:=selector_growth q κ (δ/2) hq1 hκ (by positivity)
  obtain ⟨C,hC⟩:=values_bdd ψ ha hn hne κ η hκ hη hη'
  refine ⟨max A (max B C),?_⟩
  intro n hnN D t hJ j hj hj'
  let I:=win D.a D.H t j
  let sc:=q^((1-η)*(t:ℝ))
  let M:=Mstar ψ κ η n
  let Y:=q^((δ/2)*(n:ℝ))*(Real.sqrt M+q^(-η*κ*(n:ℝ))*M)
  let S:=fun r j=>DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ D.f D.b D.a D.H D.ds r j
  have hM:0≤M:=zero_le_one.trans (one_le_M (hC n (by omega)))
  have hs0:0<sc:=Real.rpow_pos_of_pos q0 _
  have hY:0≤Y:=by dsimp [Y];positivity
  have hd0:=sel_nonneg D.ds.card
  have hcard:(I.card:ℝ)≤4*(n:ℝ)+1:=by
    have hh:=D.hHa;have hh':=D.han
    dsimp[I,win];rw [Nat.card_Icc];exact_mod_cast (show _ ≤ 4*n+1 by omega)
  change sc*(∑r∈I,(S r j-S r (j+1))) ≤ q^(δ*(n:ℝ))*(1+Real.sqrt M+q^(-(η*κ/2)*(n:ℝ))*M)
  by_cases hd:D.ds.sum=D.a
  · have hh (r) (hr:r∈I) (e:ℕ) (he:e≤1) : sc*|S r (j+e)|≤selectorCost D.ds.card*Y:=by
      have hsample:=hs D.f D.b D.a D.H r (j+e) D.ds hd D.hf (Y/sc) (div_nonneg hY hs0.le)
        (fun d hd' f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃ => (le_div_iff₀ hs0).mpr (by
         rw [mul_comm];exact hA n (by omega) D hd hJ j hj hj' r hr e he d hd' f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃))
      apply (mul_le_mul_of_nonneg_left hsample hs0.le).trans
      exact le_of_eq (by field_simp)
    calc
     _ = ∑r∈I,sc*(S r j-S r (j+1)):=mul_sum ..
     _ ≤ ∑r∈I,2*selectorCost D.ds.card*Y:=by
       apply sum_le_sum;intro r hr
       have h0:=hh r hr 0 (by decide);have h1:=hh r hr 1 (by decide)
       change sc*|S r j|≤_ at h0
       have h' := mul_le_mul_of_nonneg_left (le_abs_self (S r j)) hs0.le
       have h'' :=mul_le_mul_of_nonneg_left (neg_abs_le (S r (j+1))) hs0.le
       linarith
     _ ≤ (2*(4*(n:ℝ)+1)*selectorCost D.ds.card)*Y:=by
       simp only [sum_const,nsmul_eq_mul]
       calc
        (I.card:ℝ)*(2*selectorCost D.ds.card*Y) ≤ (4*(n:ℝ)+1)*(2*selectorCost D.ds.card*Y) :=
         mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hd0) hY)
        _ = _ := by ring
     _ ≤ q^((δ/2)*(n:ℝ))*Y:=mul_le_mul_of_nonneg_right (hB n (by omega) D.ds (hd ▸ D.han) D.hd) hY
     _ = q^(δ*(n:ℝ))*(Real.sqrt M+q^(-η*κ*(n:ℝ))*M):=by
       dsimp [Y];rw [←mul_assoc,←Real.rpow_add q0];congr 2;ring
     _ ≤ _ :=by
       apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg q0.le _)
       have he0 : -η*κ*(n:ℝ)≤-(η*κ/2)*(n:ℝ):=by
         nlinarith [mul_nonneg (mul_nonneg hη.le hκ.le) (Nat.cast_nonneg n : 0≤(n:ℝ))]
       have hu:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1.le he0) hM
       linarith
  · have hz (r j):S r j=0:=sample_empty _ ψ ha hn hne D.f D.b D.a D.H r j D.ds hd
    simp_rw [hz];simp only [sub_self,sum_const_zero,mul_zero];positivity
end
end DSWSharedEnd
end
end BreachPort
