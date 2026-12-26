import Conjectures.ArxivProblems.HoweRigidTwo.Band25
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.FieldSimp

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section SieveLowPrice. -/
section
open Filter RigidTwo.SieveDyadic RigidTwo.SieveLow RigidTwo.SieveShift

namespace RigidTwo.SieveLowPrice

variable {v : ℕ}

set_option maxHeartbeats 650000 in
theorem numerator (hv : 1 ≤ v) :
    2*level v*((deg v+1+1:ℕ):ℝ)/(SieveLandau.scale (top v)/400) +
      4*Real.exp 1*axis v*(11/10) ≤ 1000000000000*(v:ℝ)^8 := by
  have hi : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0:ℝ) < v := by linarith
  obtain ⟨hl,hu⟩ := axis_bounds hv
  have ha : 0 < axis v := (by positivity : 0 < (v:ℝ)^8/2).trans_le hl
  have h1 := mul_le_mul exp_bounds.2 hu ha.le (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left log_bounds.2 (by positivity : 0 ≤ (v:ℝ)^5)
  have h3 := mul_le_mul_of_nonneg_left log_bounds.2 (by positivity : 0 ≤ (v:ℝ)^2)
  rw [scale_eq,div_div_eq_mul_div,div_div_eq_mul_div,div_one]
  unfold deg level
  push_cast
  linarith [pow_le_pow_right₀ hi (by decide : 2 ≤ 8),
    pow_le_pow_right₀ hi (by decide : 5 ≤ 8),pow_nonneg hp.le 8]

set_option maxHeartbeats 650000 in
theorem bound : ∀ᶠ v : ℕ in atTop,
    cost (axis v) (width v) (level v) (deg v) (top v) ≤ 1/(2:ℝ)^(15*v) := by
  filter_upwards [eventually_ge_atTop 1000,input,dominates 1000000000000 8] with v hv h hh
  have hv' : 1 ≤ v := by omega
  have hp : (0:ℝ) < v := by exact_mod_cast hv'
  have ha : 0 < SieveLandau.scale (top v) := by
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [scale_eq]
    positivity
  have hm : 16*v ≤ deg v := by
    have h3 := Nat.pow_le_pow_right hv' (by decide : 1 ≤ 3)
    unfold deg
    rw [pow_one] at h3
    omega
  refine (SieveLowCost.bound h.pos h.width h.top ha (gap hv).2 hm (decay hv')).trans ?_
  refine (div_le_div_of_nonneg_right ((numerator hv').trans hh) (by positivity)).trans_eq ?_
  rw [show 16*v = v + 15*v by omega,pow_add,← div_div,div_self (by positivity)]

end RigidTwo.SieveLowPrice
end

/- Upstream section SieveMass. -/
section
open scoped BigOperators Classical
open RigidTwo.SieveMean RigidTwo.SieveProfile RigidTwo.SievePhi

namespace RigidTwo.SieveMass

variable {u : ℝ} {Y₀ Y T m p : ℕ}

set_option maxHeartbeats 600000 in
theorem lower (hu : 0 < u) (ht : Real.exp u = T)
    (hm : (m:ℝ) * Real.log 8 ≤ u/2) (hp : p ∈ Finset.Ioc T (8*T)) :
    1/2 ≤ shape u m p := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp hp
  have ht' : 0 < (T : ℝ) := ht ▸ Real.exp_pos u
  have hup : u ≤ Real.log p := by
    rw [← Real.exp_le_exp,Real.exp_log (by exact_mod_cast (show 0 < p by omega)),ht]
    exact_mod_cast hl.le
  have hhi : Real.log p ≤ Real.log 8 + u := by
    have hh' := Real.log_le_log (by exact_mod_cast (show 0 < p by omega) : (0:ℝ) < p)
      (by exact_mod_cast hh : (p:ℝ) ≤ 8*T)
    rwa [Real.log_mul (by norm_num) ht'.ne',← ht,Real.log_exp] at hh'
  have hv : 1 ≤ Real.log p / u := (one_le_div hu).mpr hup
  unfold shape phi
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
    (le_mul_of_one_le_left (Real.exp_pos _).le hv) m)
  rw [← Real.exp_nat_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg m)]

set_option maxHeartbeats 600000 in
theorem mass : ∃ T₀ : ℕ, ∀ {T Y₀ Y m : ℕ} {u : ℝ}, T₀ ≤ T → Y₀ ≤ T → 8*T ≤ Y →
    0 < u → Real.exp u = T → (m:ℝ) * Real.log 8 ≤ u/2 →
    1/16 ≤ ∑ p ∈ tags Y₀ Y, w (shape u m) p := by
  obtain ⟨T₀,hT⟩ := SieveChebyshev.block
  refine ⟨T₀,?_⟩
  intro T Y₀ Y m u h0 hl hh hu ht hm
  have hlog : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hsub : tags T (8*T) ⊆ tags Y₀ Y := by
    intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl.trans_lt hi,hj.trans hh⟩,hp⟩
  calc
    _ ≤ 1/2 * (Real.log 2 / 4) := by linarith
    _ ≤ 1/2 * ∑ p ∈ tags T (8*T), Real.log p / p :=
      mul_le_mul_of_nonneg_left (hT T h0) (by norm_num)
    _ ≤ ∑ p ∈ tags T (8*T), w (shape u m) p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hp
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (lower hu ht hm hi)
        (Real.log_nonneg (by exact_mod_cast hr.pos))) (Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ hp _ => (SievePoint.weight (fun n _ => good hu m n) hp).1

end RigidTwo.SieveMass
end

/- Upstream section SieveReady. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.SieveCrt RigidTwo.SievePrimitive RigidTwo.SieveMain
open RigidTwo.SieveRaw RigidTwo.HitDesign RigidTwo.MasterAverage RigidTwo.SieveSample
open RigidTwo.SieveBands RigidTwo.SieveMean RigidTwo.SievePoint RigidTwo.SieveChoice
open RigidTwo.SieveProfile

namespace RigidTwo.SieveReady

variable {ι : Type*} [Fintype ι] {d P z N E L n Y Y₀ F R k u D W T m : ℕ}
    {e t a H K B : ℝ} {except : Packet → Prop}

set_option maxHeartbeats 650000 in
theorem mask (s : Plan D W R P T except) (hD : 16 ≤ D) :
    ∃ C : Finset (U P), Balanced C except := by
  rcases s.mode with ⟨_,rfl,rfl⟩|⟨_,hp,hp',_,q,χ,hq,hc,hi,hχ,rfl⟩
  · exact ⟨_,SieveRaw.trivial⟩
  · letI : Fact P.Prime := ⟨hp⟩
    letI : NeZero q := ⟨hq.ne'⟩
    exact single (by omega) hc χ hi hχ

set_option maxHeartbeats 650000 in
theorem packets_bound (s : Plan D W R P T except) (h : SieveLow.Input a H K m R Y₀ Y)
    (j : ℕ) (i : Packet) (hi : i ∈ packets j T except) :
    ‖weighted Y₀ Y (shape a (m+1)) i‖ ≤ SieveLow.cost a H K m R := by
  obtain ⟨⟨hq,ht⟩,_,hχ,he⟩ := SieveBands.mem.mp hi
  exact SieveLow.bound h s i.2 hq ht hχ he

set_option maxHeartbeats 650000 in
theorem range (s : Plan D W (W^4) P T except) (hw : 0 < W) (hd : d^4 ≤ W) :
    (P = 1 ∨ P.Prime ∧ D < P) ∧ P ≤ W ∧ W ≤ T ∧ (P*d^2)^2 ≤ T := by
  rw [mul_pow,← pow_mul]
  have h (i j : ℕ) (h : i ≤ j) := Nat.pow_le_pow_right hw h
  rcases s.mode with ⟨rfl,rfl,_⟩|⟨rfl,hp,hD,hP,_⟩
  · exact ⟨.inl rfl,hw,le_rfl,by simpa using hd⟩
  · refine ⟨.inr ⟨hp,hD⟩,hP,by simpa using h 1 4 (by decide),?_⟩
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hP 2) hd).trans
      ((pow_succ W 2).symm.le.trans (h 3 4 (by decide)))

set_option maxHeartbeats 650000 in
theorem supply : ∃ T₀ : ℕ, ∀ {ι : Type*} [Fintype ι]
    {d P z N E L n Y Y₀ F R k u D W T m V : ℕ}
    {e t a H K B : ℝ} {except : Packet → Prop} (G : Pool ι d) [NeZero d] [NeZero P] (A : ℕ)
    (_s : Plan D W R P T except) (_h : SieveLow.Input a H K m R Y₀ Y)
    (_ : T₀ ≤ V) (_ : Y₀ ≤ V) (_ : 8*V ≤ Y) (_ : Real.exp a = V)
    (_ : ((m+1:ℕ):ℝ) * Real.log 8 ≤ a/2) (_ : 16 ≤ D) (_ : 1 < z)
    (_ : P.Coprime d) (_ : P.Coprime (modulus G.S)) (_ : d.Coprime (modulus G.S))
    (_ : SievePaid.small ∣ d) (_ : G.X ≤ Y₀) (_ : z ≤ Y₀) (_ : P ≤ Y₀) (_ : d ≤ Y₀)
    (_ : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ N)
    (_ : 0 < e) (_ : 0 < t) (_ : 0 < T) (_ : 0 < u) (_ : u^2 ≤ Y₀) (_ : Y ≤ 2^k)
    (c : Cover Y F N)
    (_ : SieveSmall.cap (P*d^2) T (SieveLow.cost a H K m R + error k Y₀ Y)
      (SieveMean.cost k u Y₀ Y F) ((factor z + G.K) / t) +
      high c (P*d^2) (z^441) Y₀ (height Y) e ≤ 1/100)
    (_ : 0 < L)
    (_ : ∀ Q ⊆ G.S, Q.card ≤ G.K →
      ((L^2 * Nat.card {y : U (modulus Q) // y^E = 1} : ℕ):ℝ) ≤ B)
    (_ : SieveQuota.Bounds P d z G.K G.z n Y B e t (height Y / Y₀)),
    99/100 ≤ chance G.S G.p (event G (tags Y₀ Y) z E A L n Y) := by
  obtain ⟨T₀,hT⟩ := SieveMass.mass
  refine ⟨T₀,?_⟩
  intro ι _ d P z N E L n Y Y₀ F R k u D W T m V e t a H K B except G _ _ A s h hv hl hh ha hm hD hz hpd hpq hdq hpaid hX hZ hp hd hn he ht hR hu
    hu' hk c hcost hL hi hBounds
  obtain ⟨C,hc⟩ := mask s hD
  have hP : P = 1 ∨ P.Prime := s.mode.imp (fun h => h.2.1) (fun h => h.2.1)
  have hy : Y₀ ≤ Y := by omega
  refine SievePoint.supply G A hz hP hpd hpq hdq hpaid hX hZ hp hd hc hn he ht hR
    (SieveLow.nonneg h s.small) hu hu' hy hk (fun n _ => good h.pos (m+1) n)
    (peak h.pos (Nat.succ_pos m) _ _) c (packets_bound s h _) hcost ?_
  intro Q hQ hj
  have hq : NeZero (modulus Q) :=
    ⟨(MasterLaw.squarefree (fun p h => G.highPrime p (hQ h))).ne_zero⟩
  exact SieveQuota.terms hz hc he.le (hT hv hl hh h.pos ha hm) hL hq (hi Q hQ hj) hBounds

end RigidTwo.SieveReady
end

/- Upstream section SieveConfigured. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.SieveDyadic RigidTwo.SieveRadix RigidTwo.SievePolynomial
open RigidTwo.MasterCrt RigidTwo.SieveCrt RigidTwo.SieveMean RigidTwo.SieveSample
open RigidTwo.HitDesign RigidTwo.MasterAverage

namespace RigidTwo.SieveConfigured

set_option maxHeartbeats 850000 in
theorem supply {D : ℕ} (hD : 16 ≤ D) (j : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∃ P : ℕ, (P = 1 ∨ P.Prime ∧ D < P) ∧ P ≤ cut v ∧
    ∀ {ι : Type*} [Fintype ι] {d z E L n : ℕ} {B : ℝ} (G : Pool ι d) [NeZero d] (A : ℕ),
    1 < z → z^441 ≤ radix v → d^4 ≤ cut v → G.X ≤ lo v → G.K ≤ v^9 → v^30 ≤ G.z →
    P.Coprime d → P.Coprime (modulus G.S) → d.Coprime (modulus G.S) → SievePaid.small ∣ d →
    (P*d^2) * G.X^G.K * max (z^441) G.X ≤ (hi v)^j →
    0 < L → 0 < B →
    (∀ Q ⊆ G.S, Q.card ≤ G.K →
      ((L^2 * Nat.card {y : U (modulus Q) // y^E = 1} : ℕ):ℝ) ≤ B) →
    ((n:ℝ) + 2*((hi v:ℝ)+1)/z) * ((d:ℝ)^2*B) * (v:ℝ)^30 ≤ lo v →
    (d:ℝ)^2 * B * P * (v:ℝ)^30 ≤ radix v →
    99/100 ≤ chance G.S G.p (event G (tags (lo v) (hi v)) z E A L n (hi v)) := by
  obtain ⟨B₀,hB⟩ := SieveChoice.choose D
  obtain ⟨T₀,hT⟩ := SieveReady.supply
  filter_upwards [eventually_ge_atTop 20000,eventually_ge_atTop B₀,eventually_ge_atTop T₀,
    SieveShift.input,SieveLowPrice.bound,SievePolynomial.shape (200*j),dominates 1 9]
    with v hv hB' hT' hinput hcost hpoly h9
  obtain ⟨ht,h0,_,hy,hmid,h8⟩ := SieveRadix.shape hv
  have hw : 0 < cut v := by unfold cut; positivity
  have hwt : cut v ≤ top v := le_self_pow₀ hw (by decide : (4:ℕ) ≠ 0)
  have hv9 : v^9 ≤ cut v := by
    rw [one_mul] at h9
    unfold cut
    exact_mod_cast h9
  have hvc : v ≤ cut v := (le_self_pow₀ (by omega : 1 ≤ v) (by decide : (9:ℕ) ≠ 0)).trans hv9
  obtain ⟨P,T,except,s⟩ := hB (top v) (hB'.trans (hvc.trans hwt)) (cut v) hwt
  obtain ⟨hP,hp,ht',_⟩ := SieveReady.range s hw (by simp : (0:ℕ)^4 ≤ cut v)
  refine ⟨P,hP,hp,?_⟩
  intro ι _ d z E L n B G _ A hz hZ hd hX hk hx hpd hpq hdq hpaid hn hl hb hiq hsize hindex
  haveI : NeZero P := ⟨by rcases hP with h|h <;> omega⟩
  have hrad := hwt.trans ht
  have hbr : 1 ≤ radix v := hw.trans_le hrad
  have hbl := (le_self_pow₀ hbr (by decide : (10000:ℕ) ≠ 0)).trans h0
  have hcl := hrad.trans hbl
  have hzl := (le_self_pow₀ hz.le (by decide : (441:ℕ) ≠ 0)).trans (hZ.trans hbl)
  have hdl := (le_self_pow₀ (NeZero.pos d) (by decide : (4:ℕ) ≠ 0)).trans (hd.trans hcl)
  have hh := hpoly hz hzl hk
  have hN : (hi v)^j ≤ ((radix v)^100)^(2*(200*j)) := by
    rw [← pow_mul,show 100*(2*(200*j)) = 40000*j by omega,pow_mul]
    exact Nat.pow_le_pow_left hy _
  have hδ : SieveLow.cost (axis v) (SieveDyadic.width v) (level v) (deg v) (top v) ≤
      1/(cut v:ℝ)^15 := by
    unfold cut
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm v 15]
    exact hcost
  obtain ⟨c,hc⟩ := SieveBudget.bound hh ht' s.upper
    (SieveReady.range s hw hd).2.2.2 hZ hN hδ
  have hquota := SieveWindowQuota.bound hv hz hzl hk hx (hk.trans (hv9.trans hrad))
    hZ (NeZero.pos d) hb hsize hindex
  have hU : (radix v ^ 1000)^2 ≤ lo v := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hbr (by decide : 1000*2 ≤ 10000)).trans h0
  have ha := (SieveShift.shifts (by omega : 1000 ≤ v)).2.2.2.2
  have hvp : 0 < v := by omega
  exact hT G A s hinput (hT'.trans (hvc.trans (hcl.trans hmid))) hmid h8 (centre v)
    ha hD hz hpd hpq hdq hpaid hX hzl (hp.trans hcl) hdl hn (by positivity)
    (by unfold tol; positivity) (hw.trans_le ht') (by positivity) hU le_rfl c hc hl hiq hquota

end RigidTwo.SieveConfigured
end

/- Upstream section SieveBridgeCount. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.SieveDyadic RigidTwo.SieveMean RigidTwo.SieveRadix

namespace RigidTwo.SieveBridgeCount

set_option maxHeartbeats 650000 in
theorem count : ∀ᶠ v : ℕ in atTop,
    lo v ≤ (tags (lo v) (hi v)).card * v^30 := by
  obtain ⟨T,hT⟩ := SieveMass.mass
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 20000,dominates 1 1] with v ht hv h
  obtain ⟨_,_,_,_,hl,hh⟩ := SieveRadix.shape hv
  have he : v ≤ cut v := by
    rw [one_mul,pow_one] at h
    unfold cut
    exact_mod_cast h
  have hvi : 1 ≤ v := by omega
  have h0 : T ≤ mid v := ht.trans (he.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_self_pow₀ hvi (by decide : (8:ℕ) ≠ 0))).trans hl))
  have hs := SieveShift.shifts (by omega : 1000 ≤ v)
  have hu := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ha : 0 < axis v := by unfold axis; positivity
  have hm := hT h0 hl hh ha (centre v) hs.2.2.2.2
  have hx : 0 < lo v := by unfold lo; positivity
  have hy : 0 < SievePoint.height (hi v) := by
    have hh' : 1 ≤ hi v := by unfold hi; exact Nat.one_le_pow _ _ (by decide)
    exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by exact_mod_cast hh'))
  have hs' : 1/16 ≤ ∑ _p ∈ tags (lo v) (hi v), (v:ℝ)^10 / lo v := by
    refine hm.trans (Finset.sum_le_sum fun p hp => ?_)
    have hl' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (SievePoint.weight (fun n _ => SieveProfile.good ha (deg v+1) n) hp).2.trans
      ((div_le_div_of_nonneg_left hy.le (by positivity) (Nat.cast_le.mpr hl'.le)).trans
        (div_le_div_of_nonneg_right (SievePolynomial.height hv).2 (by positivity)))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by norm_num)
    (by positivity),one_mul,mul_assoc] at hs'
  have hv16 : (16:ℝ) ≤ v := by exact_mod_cast (show 16 ≤ v by omega)
  have he' : (v:ℝ)^10 * 16 ≤ (v:ℝ)^30 := by
    refine (mul_le_mul_of_nonneg_left hv16 (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  exact_mod_cast hs'.trans (mul_le_mul_of_nonneg_left he' (by positivity))

set_option maxHeartbeats 650000 in
theorem quotas {X Y n z M b P : ℕ} (hx : 0 < X) (hxy : X ≤ Y) (hz : 1 < z)
    (hp : P^2 ≤ b) (hu : z^441 ≤ b) (hn : 2*n*M ≤ X) (hr : 8*Y*M ≤ z*X) :
    ((n:ℝ) + 2*((Y:ℝ)+1)/z)*M ≤ X ∧ M*P ≤ b := by
  have hy : 1 ≤ Y := hx.trans_le hxy
  have h1 : 2*(n:ℝ)*M ≤ X := by exact_mod_cast hn
  have h2 : 8*(Y:ℝ)*M ≤ (z:ℝ)*X := by exact_mod_cast hr
  constructor
  · have hh : (1:ℝ) ≤ Y := by exact_mod_cast hy
    rw [add_mul]
    have he : 2*((Y:ℝ)+1)/z*M ≤ (X:ℝ)/2 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) M)]
    linarith
  · have hm : M ≤ z := by
      apply Nat.le_of_mul_le_mul_right _ hx
      exact (show M*X ≤ 8*Y*M by nlinarith [Nat.mul_le_mul_right M hxy]).trans hr
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,sq b]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hm _).trans
      ((Nat.pow_le_pow_right hz.le (by decide : 2 ≤ 441)).trans hu)) hp

end RigidTwo.SieveBridgeCount
end

/- Upstream section SieveTorsion. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt

namespace RigidTwo.SieveTorsion

set_option maxHeartbeats 600000 in
private theorem local_bound {p : ℕ} (hp : p.Prime) (E : ℕ) :
    Nat.card {y : (ZMod p)ˣ // y^E = 1} ≤ Nat.gcd (p-1) E := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let d := Nat.gcd (p-1) E
  have hd : 0 < d := Nat.gcd_pos_of_pos_left E (Nat.sub_pos_of_lt hp.one_lt)
  have hc : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have he (y : (ZMod p)ˣ) : y^E = 1 ↔ y^d = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
    have hn : orderOf y ∣ p-1 := hc ▸ orderOf_dvd_natCard y
    exact ⟨Nat.dvd_gcd hn, fun h => h.trans (Nat.gcd_dvd_right _ _)⟩
  letI : Fintype {y : (ZMod p)ˣ // y^d = 1} := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.subtypeEquivRight he), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le hd

set_option maxHeartbeats 600000 in
theorem bound {Q : Finset ℕ} (hQ : MasterCrt.Primes Q) (E : ℕ) :
    Nat.card {y : (ZMod (MasterCrt.modulus Q))ˣ // y^E = 1} ≤
      ∏ p ∈ Q, Nat.gcd (p-1) E := by
  have hsplit (y : (ZMod (modulus Q))ˣ) :
      y^E = 1 ↔ ∀ p : ↥Q, (split hQ y p)^E = 1 := by
    constructor
    · intro hy p
      have hh := congrFun (congrArg (split hQ) hy) p
      rw [map_pow, map_one] at hh
      exact hh
    · intro hy
      apply (split hQ).injective
      rw [map_pow, map_one]
      exact funext hy
  let e : {y : (ZMod (modulus Q))ˣ // y^E = 1} ≃
      (∀ p : ↥Q, {y : (ZMod p.val)ˣ // y^E = 1}) :=
    ((split hQ).toEquiv.subtypeEquiv hsplit).trans Equiv.subtypePiEquivPi
  calc
    _ = Nat.card (∀ p : ↥Q, {y : (ZMod p.val)ˣ // y^E = 1}) := Nat.card_congr e
    _ = ∏ p : ↥Q, Nat.card {y : (ZMod p.val)ˣ // y^E = 1} := Nat.card_pi
    _ ≤ ∏ p : ↥Q, Nat.gcd (p.val-1) E :=
      Finset.prod_le_prod' fun p _ => local_bound (hQ p.val p.property) E
    _ = _ := Finset.prod_coe_sort Q (fun p => Nat.gcd (p-1) E)

end RigidTwo.SieveTorsion
end

/- Upstream section SieveBridge. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.SieveDyadic RigidTwo.SieveRadix RigidTwo.SieveMean
open RigidTwo.MasterCrt RigidTwo.HitDesign RigidTwo.MasterAverage RigidTwo.SieveSample

namespace RigidTwo.SieveBridge

variable {ι : Type*} [Fintype ι] {d v j P z E L n c : ℕ}

set_option maxHeartbeats 850000 in
noncomputable abbrev primes (v : ℕ) := tags (lo v) (hi v)

set_option maxHeartbeats 850000 in
def index (L c K : ℕ) := L^2 * c^K
set_option maxHeartbeats 850000 in
def units (d L c K v : ℕ) := d^2 * index L c K * v^30

set_option maxHeartbeats 850000 in
structure Needs (G : Pool ι d) (v j P z E L n c : ℕ) : Prop where
  hz : 1 < z
  hZ : z^441 ≤ radix v
  hd : d^4 ≤ cut v
  hX : G.X ≤ lo v
  hk : G.K ≤ v^9
  hx : v^30 ≤ G.z
  hpd : P.Coprime d
  hpq : P.Coprime (modulus G.S)
  disj : ∀ p ∈ G.S, ¬p ∣ d
  ambient : G.X^G.K ≤ (hi v)^j
  hl : 0 < L
  hc : 0 < c
  torsion : ∀ p ∈ G.S, Nat.gcd (p-1) E ≤ c
  size : 2*n*units d L c G.K v ≤ lo v
  rough : 8*hi v*units d L c G.K v ≤ z*lo v

set_option maxHeartbeats 850000 in
theorem tag_count {G : Pool ι d} [NeZero d] (h : Needs G v j P z E L n c)
    (hv : 0 < v) (hT : lo v ≤ (primes v).card * v^30) : n ≤ (primes v).card := by
  have hnz : 0 < index L c G.K := Nat.mul_pos (pow_pos h.hl _) (pow_pos h.hc _)
  have he : n ≤ 2*n*(d^2 * index L c G.K) :=
    (by omega : n ≤ 2*n).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos
      (pow_pos (NeZero.pos d) _) hnz))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hv 30)
  exact (Nat.mul_le_mul_right _ he).trans (by rw [mul_assoc (2*n)]; exact h.size.trans hT)

set_option maxHeartbeats 850000 in
theorem index_le {G : Pool ι d} (h : Needs G v j P z E L n c)
    (Q : Finset ℕ) (hq : Q ⊆ G.S) (hk : Q.card ≤ G.K) :
    L^2 * Nat.card {y : (ZMod (modulus Q))ˣ // y^E = 1} ≤ index L c G.K := by
  refine Nat.mul_le_mul_left _ ((SieveTorsion.bound (fun p hp => G.highPrime p
    (hq hp)) E).trans ?_)
  calc
    _ ≤ ∏ _p ∈ Q, c := Finset.prod_le_prod' fun p hp => h.torsion p (hq hp)
    _ ≤ c^G.K := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right h.hc hk

universe u

set_option maxHeartbeats 850000 in
def Law (v j P : ℕ) : Prop :=
  ∀ {ι : Type u} [Fintype ι] {d z E L n c : ℕ} (G : Pool ι d) [NeZero d] (A : ℕ),
    SievePaid.small ∣ d → Needs G v j P z E L n c →
    99/100 ≤ chance G.S G.p (event G (primes v) z E A L n (hi v))

set_option maxHeartbeats 850000 in
theorem supply {D : ℕ} (hD : 16 ≤ D) (j : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∃ P : ℕ, (P = 1 ∨ P.Prime ∧ D < P) ∧ P ≤ cut v ∧ Law.{u} v j P := by
  filter_upwards [SieveConfigured.supply.{u} hD (1+j+1),eventually_ge_atTop 20000]
    with v hs hv
  obtain ⟨P,hP,hp,hs⟩ := hs
  refine ⟨P,hP,hp,?_⟩
  intro ι _ d z E L n c G _ A hpaid h
  obtain ⟨ht,h0,_,_,hm,h8⟩ := SieveRadix.shape hv
  have hw : 0 < cut v := by unfold cut; positivity
  have hp2 := (Nat.pow_le_pow_left hp 2).trans
    ((Nat.pow_le_pow_right hw (by decide : 2 ≤ 4)).trans ht)
  have hpos : 0 < lo v := by unfold lo; positivity
  have hxy := hm.trans ((by omega : mid v ≤ 8*mid v).trans h8)
  have hnz : 0 < index L c G.K := Nat.mul_pos (pow_pos h.hl _) (pow_pos h.hc _)
  obtain ⟨h1,h2⟩ := SieveBridgeCount.quotas hpos hxy h.hz hp2 h.hZ h.size h.rough
  have hbr : 1 ≤ radix v := (Nat.one_le_pow 4 (cut v) hw).trans ht
  have hb := ((le_self_pow₀ hbr (by decide : (10000:ℕ) ≠ 0)).trans h0).trans hxy
  have hdx : d^2 ≤ cut v := (Nat.pow_le_pow_right (NeZero.pos d)
    (by decide : 2 ≤ 4)).trans h.hd
  have hpd : P*d^2 ≤ hi v := (Nat.mul_le_mul hp hdx).trans (by
    rw [← sq]
    exact (Nat.pow_le_pow_right hw (by decide : 2 ≤ 4)).trans (ht.trans hb))
  have hn : (P*d^2) * G.X^G.K * max (z^441) G.X ≤ (hi v)^(1+j+1) := by
    rw [pow_succ (hi v) (1+j),pow_add (hi v) 1 j,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul hpd h.ambient)
      (max_le (h.hZ.trans hb) (h.hX.trans hxy))
  have hdq : d.Coprime (modulus G.S) := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((G.highPrime p hp).coprime_iff_not_dvd.mpr (h.disj p hp)).symm
  refine hs (B := (index L c G.K:ℝ)) G A h.hz h.hZ h.hd h.hX h.hk h.hx h.hpd h.hpq
    hdq hpaid hn h.hl (by positivity) (fun Q hQ hk => Nat.cast_le.mpr (index_le h Q hQ hk)) ?_ ?_
  · unfold units at h1
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← mul_assoc] at h1
    exact h1
  · have hh : (units d L c G.K v:ℝ)*P ≤ radix v := by exact_mod_cast h2
    unfold units at hh
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hh
    exact le_trans (le_of_eq (by ring)) hh

end RigidTwo.SieveBridge
end

/- Upstream section SieveMixFee. -/
section
open scoped BigOperators Classical
open RigidTwo.TestSpectrum RigidTwo.WordRange

namespace RigidTwo.SieveMixFee

set_option maxHeartbeats 600000 in
noncomputable def threshold (Y B J s j : ℕ) : ℝ :=
  1 + (100*(J : ℝ))*(((Y : ℝ)*Y)*(((MixBucket.cap Y B J j : ℝ)*MixBucket.cap Y B J j)*
    (8*32^s/(j : ℝ)^s)))

set_option maxHeartbeats 600000 in
theorem pos (Y B J s j : ℕ) : 0 < threshold Y B J s j := by
  unfold threshold
  positivity

set_option maxHeartbeats 600000 in
theorem bound {ι β : Type*} [Fintype ι] {M : Finset β} {d : ℕ} {l : Labels M}
    {P : Population ι l d} {R : ℕ → ℕ} {r : ∀ a, ℕ → (ZMod (R a))ˣ}
    {T : Finset ℕ} {m J Y B : ℕ} (U : MixSuccess.Input P r T m J)
    (hc : U.C = MixBucket.cap Y B J) (ht : U.t = threshold Y B J P.s)
    (hy : T.card ≤ Y) : (∑ j ∈ Finset.Ioc m J, MixSuccess.fee U j) ≤ 1/100 := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.mpr ((Nat.zero_le m).trans_lt U.lt)
  have hc' : (T.card : ℝ) ≤ Y := Nat.cast_le.mpr hy
  calc
    _ ≤ ∑ _j ∈ Finset.Ioc m J, (1 : ℝ)/(100*J) := by
      apply Finset.sum_le_sum
      intro j _
      let C := ((MixBucket.cap Y B J j : ℝ)*MixBucket.cap Y B J j)*(8*32^P.s/(j : ℝ)^P.s)
      let q := ((Y : ℝ)*Y)*C
      have hNum : ((T.card : ℝ)*T.card)*C ≤ q :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc' hc' (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by dsimp only [C]; positivity)
      rw [MixSuccess.fee, hc, ht]
      change ((T.card : ℝ)*T.card)*C / (1 + (100*(J : ℝ))*q) ≤ _
      have hDen : 0 < 1 + (100*(J : ℝ))*q := pos Y B J P.s j
      refine (div_le_div_of_nonneg_right hNum hDen.le).trans ?_
      apply (div_le_div_iff₀ hDen (by positivity)).mpr
      rw [one_mul, mul_comm q]
      exact le_add_of_nonneg_left zero_le_one
    _ = ((Finset.Ioc m J).card : ℝ) * (1/(100*J)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (1/(100*J)) := by
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
      rw [Nat.card_Ioc]
      exact Nat.sub_le _ _
    _ = _ := by field_simp

end RigidTwo.SieveMixFee
end

/- Upstream section SieveMixBuild. -/
section
open scoped BigOperators Classical
open RigidTwo.MasterCrt RigidTwo.HitDesign RigidTwo.HitTorsion RigidTwo.SieveRough RigidTwo.SieveMixFee

namespace RigidTwo.SieveMixBuild

variable {ι : Type*} [Fintype ι] {d : ℕ} {G : Pool ι d}
    {T : Finset ℕ} {m J Y B z a n V L H : ℕ}

set_option maxHeartbeats 650000 in
noncomputable def pairs (Y B z n : ℕ) : ℝ :=
  (↑(Y * (B * (2 * (Y / z + 1))) : ℕ) : ℝ) +
    (↑(n+1 : ℕ) : ℝ) * (4 ^ (B+B) * (2 * (Y:ℝ))^2 * (z:ℝ) ^ (-29/100 : ℝ))

set_option maxHeartbeats 650000 in
noncomputable def price (C : Control V) (d K L H m J s Y B z n : ℕ) :=
  ∑ j ∈ Finset.Ioc m J, (amount C d K L H J j:ℝ) *
    Real.sqrt (pairs Y B z n + threshold Y B J s j)

set_option maxHeartbeats 650000 in
structure Limits (G : Pool ι d) (m J Y B z n : ℕ) : Prop where
  hz : 1 < z
  hx : G.X ≤ z
  hy : 0 < Y
  width : Y^2 ≤ z^B
  lt : m < J
  max : J ≤ G.qmax
  small : 1000 * Real.log J ≤ Real.log G.X
  lower : 100 * Real.log 2 ≤ Real.log z / 3
  sep : 100 * Real.log G.X ≤ Real.log z
  cover : 23 * Real.log ((2:ℝ)^n * z) / (10 * Real.log G.X) + 1 ≤ (G.X:ℝ)^(1/200:ℝ)
  big : (Y:ℝ)^4 ≤ 2^n * z

set_option maxHeartbeats 650000 in
theorem build [Nonempty ι] (C : Control V)
    (h : Limits G m J Y B z n) (hT : ∀ a ∈ T, 1 < a ∧ a ≤ Y) (ht : T.card ≤ Y)
    (hp : price C d G.K L H m J G.s Y B z n ≤ a) :
    ∃ U : MixSuccess.Input (population G) (rep T z) T m J,
      HitTorsion.price C U L H ≤ a ∧
      (∑ j ∈ Finset.Ioc m J, MixSuccess.fee U j) ≤ 1/100 := by
  have hw := data h.hy hT h.hz h.width
  have hl (b : ℕ) (_hb : b ∈ T) (i : ι) :
      (rep T z b ((population G).b i) : ZMod (R T z b)) = (population G).b i :=
    lift T b (G.prime i) ((G.hx i).trans h.hx)
  obtain ⟨U,hc,he,hd⟩ := MixInput.build (P := population G) hw (rep T z) hl
    (fun _ _ _ hp => (mem hp).2.2.2.le) (by exact Nat.zero_lt_of_lt h.hz) h.lt h.max
    h.small (threshold Y B J G.s) (fun _ _ => pos _ _ _ _ _) h.lower h.sep n h.cover h.big
  have hh : MixInput.budget T B Y z n ≤ pairs Y B z n := by
    unfold MixInput.budget pairs
    exact add_le_add (Nat.cast_le.mpr (Nat.mul_le_mul_right _ ht)) le_rfl
  refine ⟨U,?_,SieveMixFee.bound U hc he ht⟩
  apply le_trans _ hp
  unfold HitTorsion.price price
  rw [he]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add (hd.trans hh) le_rfl)) (Nat.cast_nonneg _)

end RigidTwo.SieveMixBuild
end

/- Upstream section SieveClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.HitDesign RigidTwo.HitPaid RigidTwo.HitUniform RigidTwo.HitTorsion RigidTwo.HitJoint
open RigidTwo.SieveBridge RigidTwo.SieveDyadic RigidTwo.SieveRough RigidTwo.SieveMixBuild
open RigidTwo.WordRange RigidTwo.TestSpectrum RigidTwo.CutSample

namespace RigidTwo.SieveClosure

set_option maxHeartbeats 850000 in
structure Package (v j P : ℕ) where
  ι : Type
  κ : Type
  [fi : Fintype ι]
  [fk : Fintype κ]
  d : ℕ
  [hd : NeZero d]
  G : Pool ι d
  D : Paid G
  m : ℕ
  J : ℕ
  L : ℕ
  H : ℕ
  k : ℕ
  t : ℕ
  V : ℕ
  z : ℕ
  c : ℕ
  e : ℝ
  quota : ℝ
  u : ℝ
  s : Scale D (rep (primes v) z) (primes v) m J L H k t e quota u
  rates : Rates G u V
  C : Control V
  A : κ → Band (population G)
  M : HitPlan.Master D (R (primes v) z) (primes v) k t e quota
  cover : WordGap.covers A L H
  pureRoom : ∀ i, room C (A i)
  cutRoom : Room D u s.ζ M.del
  pureFee : (∑ i, Real.sqrt (cost (A i))) ≤ 1/100
  needs : Needs G v j P z s.E L (2*(s.n+s.z)) c
  hz3 : 2 < z
  wide : 16*s.E ≤ s.A
  energy : (s.E:ℝ)^2 * s.ε ≤ D.F.card
  budget : Symbols.Budget G.X D.F.card (hi v) z s.width
    (d * SieveBridge.index L c G.K) (s.n+s.z)
  two : ∀ p ∈ G.S, 2 ^ (p-1).factorization 2 ∣ s.E
  div : 60 ∣ s.A
  B : ℕ
  n : ℕ
  limits : Limits G m J (hi v) B z n
  loss : SieveMixBuild.price C d G.K L H m J G.s (hi v) B z n ≤ s.z

end RigidTwo.SieveClosure
end

/- Upstream section CleanNeeds. -/
section
open scoped BigOperators Classical
open RigidTwo.CutoffMenu RigidTwo.PrimeStage RigidTwo.PaidFamily RigidTwo.CleanBatch
open RigidTwo.SieveBridge RigidTwo.SieveDyadic RigidTwo.SieveRadix RigidTwo.SieveRough

namespace RigidTwo.CleanNeeds

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

set_option maxHeartbeats 920000 in
def ceiling (d : Scalars X T Z U B H W) := 8*X^(CutoffPaid.count d)

set_option maxHeartbeats 920000 in
def limit (s : Menu J) (A : ℕ) (k : Fin J) := 2^(s.n k / A + 1)

set_option maxHeartbeats 920000 in
structure Bounds (d : Scalars X T Z U B H W) (v j z L N c : ℕ) : Prop where
  hz : 1 < z
  hZ : z^441 ≤ radix v
  hd : (ceiling d)^4 ≤ cut v
  hX : X ≤ lo v
  hk : d.K ≤ v^9
  hx : v^30 ≤ Z
  ambient : X^d.K ≤ (hi v)^j
  hl : 0 < L
  hc : 0 < c
  size : 2*(2*N)*units (ceiling d) L c d.K v ≤ lo v
  rough : 8*hi v*units (ceiling d) L c d.K v ≤ z*lo v

set_option maxHeartbeats 920000 in
theorem needs (b : Bounds d v j z L N c) (hc : limit s A w.q.k ≤ c) :
    Needs (pool w) v j P z (s.E w.q.k) L (2*N) c := by
  have hd : modulusD (family w) ≤ ceiling d := CutoffPaid.size w.q
  have he : units (modulusD (family w)) L c d.K v ≤ units (ceiling d) L c d.K v :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2))
  have hp := CutoffPaid.avoids w.q w.hp w.clear
  exact ⟨b.hz,b.hZ,(Nat.pow_le_pow_left hd _).trans b.hd,b.hX,b.hk,b.hx,
    hp.1,hp.2,fun _ h => PaidFamily.high (family w) h,b.ambient,b.hl,b.hc,
    fun r hr => (CutoffPool.torsion w.q w.ha r hr).trans hc,
    (Nat.mul_le_mul_left _ he).trans b.size,(Nat.mul_le_mul_left _ he).trans b.rough⟩

set_option maxHeartbeats 920000 in
theorem tags_count (b : Bounds d v j z L N c) (hc : limit s A w.q.k ≤ c)
    (hv : 0 < v) (ht : lo v ≤ (primes v).card*v^30) : N ≤ (primes v).card := by
  letI : NeZero (modulusD (family w)) := ⟨(PaidModulus.positive _).ne'⟩
  exact (show N ≤ 2*N by omega).trans (tag_count (needs w b hc) hv ht)

end RigidTwo.CleanNeeds
end

/- Upstream section CleanScale. -/
section
open scoped BigOperators Classical
open RigidTwo.CutoffMenu RigidTwo.PrimeStage RigidTwo.PaidFamily RigidTwo.CleanBatch
open RigidTwo.SieveBridge RigidTwo.SieveDyadic RigidTwo.SieveRadix RigidTwo.SieveRough

namespace RigidTwo.CleanScale

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

set_option maxHeartbeats 920000 in
noncomputable def cap (d : Scalars X T Z U B H W) := d.target + d.target/8 + d.t

set_option maxHeartbeats 920000 in
def exponent (s : Menu J) (V : ℕ) (k : Fin J) := 60*s.E k*V

set_option maxHeartbeats 920000 in
structure Plan (d : Scalars X T Z U B H W) (v z : ℕ) where
  m : ℕ
  j : ℕ
  L : ℕ
  H : ℕ
  k : ℕ
  t : ℕ
  e : ℝ
  quota : ℝ
  N : ℕ
  width : ℕ
  lists : ℕ
  loss : ℕ
  p : ℝ
  ζ : ℝ
  ε : ℝ
  hz : 0 ≤ ζ
  hN : X^d.K ≤ 2^N
  quota_le : quota ≤ lists
  hs : ε ≤ (d.t:ℝ)
  he : 0 ≤ e
  scaleF : (d.t:ℝ)*(cap d * ζ) ≤ e^2
  hδ : ε ≤ (d.t:ℝ)*ζ
  power : (j:ℝ)^2*ε ≤ (d.t:ℝ)*ζ
  ht : 0 < t
  hH : t^d.K * X^(k-1) ≤ H
  hx : X ≤ z
  rough : (hi v)^2 ≤ z^width

set_option maxHeartbeats 920000 in
structure At (a : Plan d v z) (s : Menu J) (V : ℕ) (i : Fin J) : Prop where
  hm : a.m ≤ 2^(s.n i)
  scale : (a.N:ℝ)^2 * ((s.E i:ℝ)^2 * a.ε) ≤ (d.t:ℝ)*a.ζ
  bounds : HitSieve.Bounds (CleanNeeds.ceiling d) (X^d.K) ((hi v)^2) a.width
    (s.E i) (exponent s V i) (cap d) a.p a.ε

set_option maxHeartbeats 920000 in
theorem cap_eq (f : HitPaid.Paid (pool w)) (hf : f.F.card = d.t) :
    HitPaid.cap f (d.target/8) = cap d := by
  rw [HitPaid.cap,mass w,hf,cap]

set_option maxHeartbeats 920000 in
theorem tags (v : ℕ) (a : ℕ) (ha : a ∈ primes v) : 1 < a ∧ a ≤ hi v := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
  exact ⟨lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide : 0 < 2)) hl,hu⟩

set_option maxHeartbeats 920000 in
theorem positive (v : ℕ) : 0 < hi v := Nat.one_le_pow _ _ (by decide : 0 < 2)

set_option maxHeartbeats 920000 in
theorem shrink {d₀ d₁ Y k E M : ℕ} {u p ε : ℝ} (hd : 0 < d₀) (hx : 0 < X)
    (hy : 0 < Y) (hle : d₀ ≤ d₁) (b : HitSieve.Bounds d₁ X Y k E M u p ε) :
    HitSieve.Bounds d₀ X Y k E M u p ε := by
  refine ⟨b.hp,b.hp1,b.hA,b.hE,b.he,b.half,b.coll,lt_of_le_of_lt ?_ b.hlog⟩
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hle))
    (by norm_num))) (by positivity)

set_option maxHeartbeats 920000 in
noncomputable def scale (f : HitPaid.Paid (pool w)) (hf : f.F.card = d.t)
    (a : Plan d v z) (h : At a s V w.q.k) (hz : 1 < z)
    (hn : a.lists ≤ (primes v).card) :
    HitUniform.Scale f (rep (primes v) z) (primes v) a.m a.j a.L a.H a.k a.t
      a.e a.quota (d.target/8) where
  E := s.E w.q.k
  A := exponent s V w.q.k
  N := a.N
  Y := (hi v)^2
  width := a.width
  n := a.lists
  z := a.loss
  p := a.p
  ζ := a.ζ
  ε := a.ε
  hz := a.hz
  hm := fun i hi hu => s.small _ i hi (hu.trans h.hm)
  hA := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  paid := CleanBatch.power w
  hN := a.hN
  hn := hn
  quota_le := a.quota_le
  hs := by rw [hf]; exact a.hs
  he := a.he
  scaleF := by rw [hf,cap_eq w f hf]; exact a.scaleF
  hδ := by rw [hf]; exact a.hδ
  power := by rw [hf]; exact a.power
  scale := by rw [hf]; exact h.scale
  ht := a.ht
  hH := a.hH
  hY := pow_pos (positive v) _
  bounds := by
    rw [cap_eq w f hf]
    exact shrink (PaidModulus.positive _) (pow_pos (d.hH.trans_le d.hX) _)
      (pow_pos (positive v) _) (CutoffPaid.size w.q) h.bounds
  rough := SieveRough.rough (SieveRough.data (positive v) (tags v) hz a.rough)
  lift := by
    intro b _ i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact SieveRough.lift _ _ ((pool w).prime x) (((pool w).hx x).trans a.hx)

end RigidTwo.CleanScale
end

/- Upstream section CleanBand. -/
section
open scoped BigOperators Classical
open RigidTwo.CutoffMenu RigidTwo.PrimeStage RigidTwo.PaidFamily RigidTwo.CleanBatch
open RigidTwo.SieveBridge RigidTwo.SieveDyadic RigidTwo.SieveRadix RigidTwo.SieveRough

open RigidTwo.HitDesign RigidTwo.WordRange

namespace RigidTwo.CleanBand

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

set_option maxHeartbeats 920000 in
structure Slice (d : Scalars X T Z U B H W) where
  lo : ℕ
  hi : ℕ
  L : ℕ
  q : ℕ
  e : ℕ
  h : ℕ
  j : ℕ
  F : ℝ
  pos : 0 < L
  top : (hi : ℝ) < (L : ℝ) ^ (d.m+1)
  hq : 0 < q
  max : q ≤ d.qmax
  small : 1000 * Real.log q ≤ Real.log X
  hf : F = ↑(Z ^ (e + 1) : ℕ)
  lower : 100 * Real.log 2 ≤ Real.log F / 3
  sep : 100 * Real.log X ≤ Real.log F
  cap : 23 * Real.log ((2 : ℝ) ^ j * F) / (10 * Real.log X) + 1 ≤ (X : ℝ) ^ (1 / 200 : ℝ)
  big : (↑(X ^ (d.K + d.K) : ℕ) : ℝ) ≤ 2 ^ j * F

variable (b : Slice d)

set_option maxHeartbeats 920000 in
noncomputable def band : Band (population (pool w)) :=
  ⟨b.lo,b.hi,b.L,b.q,b.e,b.h,b.j,b.F,b.pos,b.top,b.hq,b.max,b.small,b.hf,
    b.lower,b.sep,b.cap,b.big⟩

set_option maxHeartbeats 920000 in
noncomputable def charge (b : Slice d) (r : ℝ) : ℝ :=
  8 ^ (2 * (d.s + 1)) * (↑((b.L ^ 2) ^ ((d.s+1)*(d.D+1)) : ℕ) : ℝ) *
    (r * (((b.hi : ℝ) ^ 2) ^ 3 * (2 : ℝ) ^ (d.K + d.K)) * (4 / (b.q : ℝ)) ^ d.s +
    (2 ^ d.K * (d.a*(2*d.G+1)/Z) ^ (b.h + 1) + r * (b.q * (↑(b.j+1 : ℕ) : ℝ)) *
      b.F ^ (-68 / 100 : ℝ)))

set_option maxHeartbeats 920000 in
theorem cost_le : cost (band w b) ≤ charge b (CleanNeeds.ceiling d) := by
  letI : NeZero (modulusD (family w)) := ⟨(PaidModulus.positive _).ne'⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr
    ((MasterDraw.char_bound (modulusD (family w))).trans (CutoffPaid.size w.q))
  have aux {a c : ℝ} (h : a ≤ c) : charge b a ≤ charge b c := by
    have hf : 0 ≤ b.F := by rw [b.hf]; positivity
    unfold charge
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (by positivity)) (Real.rpow_nonneg hf _)))) (by positivity)
  exact aux hh

set_option maxHeartbeats 920000 in
structure Cover (a : CleanScale.Plan d v z) (C : HitTorsion.Control d.V) where
  κ : Type
  [fk : Fintype κ]
  f : κ → Slice d
  spans : ∀ i : ℕ, a.L < i → i ≤ a.H → ∃ k, (f k).lo < i ∧ i ≤ (f k).hi
  room : ∀ i j, 0 < j → j < (f i).q →
    (f i).L^((d.s+1)*(d.D+1))*X^(f i).h*C.cap j*X^(f i).e ≤ (f i).lo
  fee : (∑ i, Real.sqrt (charge (f i) (CleanNeeds.ceiling d))) ≤ 1/100

instance {a : CleanScale.Plan d v z} {C : HitTorsion.Control d.V}
    (g : Cover a C) : Fintype g.κ := g.fk

variable {a : CleanScale.Plan d v z} {C : HitTorsion.Control d.V} (g : Cover a C)

set_option maxHeartbeats 920000 in
theorem fee :
    (∑ i, Real.sqrt (cost (band w (g.f i)))) ≤ 1/100 :=
  (Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt (cost_le w (g.f i))).trans g.fee

end RigidTwo.CleanBand
end

/- Upstream section CleanMaster. -/
section
open scoped BigOperators Classical
open RigidTwo.CutoffMenu RigidTwo.PrimeStage RigidTwo.PaidFamily RigidTwo.CleanBatch
open RigidTwo.SieveBridge RigidTwo.SieveDyadic RigidTwo.SieveRadix RigidTwo.SieveRough

namespace RigidTwo.CleanMaster

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

set_option maxHeartbeats 920000 in
structure Check (a : CleanScale.Plan d v z) where
  rate : ℝ
  pos : 0 < rate
  le : rate ≤ 1
  thin : d.a*(2*d.G+1)/Z ≤ rate
  A : ℕ
  ha : 1 ≤ A
  hp : d.a*(2*d.G+1) ≤ A*rate
  K : ℕ
  j : ℕ
  u : ℕ
  hpow : X ^ j ≤ Z ^ u
  diag : X ^ K * j ^ j ≤ d.t ^ j
  B : ℕ
  h : ℕ
  s : ℕ
  gap : 12 * ((CleanNeeds.ceiling d * 1 * ((hi v)^2)^s) *
    (2^(2*j) * (1+2^u*A^K))) < a.t^(h*s)
  g : ℕ
  N : ℕ
  del : ℕ
  hq : 0 ≤ a.quota
  hB : 0 < B
  hD : d.K ≤ B
  hbin : (∑ i ∈ Finset.range (d.K + 1), B.choose i) < g
  hsmall : 4 * (a.t : ℝ) * (((h*s : ℕ) : ℝ) * a.e) ≤ d.t
  lower : (hi v : ℝ) * rate ^ a.k * ((N - 1 : ℕ) : ℝ) <
    (1/10 - ((h*s : ℕ) : ℝ) * rate / ((del + 1 : ℕ) : ℝ)) * a.quota
  need : B ^ h * g ≤ (B - d.K) ^ h * N
  count : (d.K : ℝ)+1 ≤ rate * (K+1:ℝ)
  room : d.target/8 + (↑(d.s+1 : ℕ) : ℝ) * (1 + (↑(d.D+1 : ℕ) : ℝ) * d.degree) +
    (d.m : ℝ) * d.degree + 1600 * (d.qmax : ℝ)^2 * (CleanScale.cap d * a.ζ) ≤
      d.target - 2*(d.target/8) - del * (d.degree : ℝ)

variable {a : CleanScale.Plan d v z} (b : Check a)

set_option maxHeartbeats 920000 in
theorem rate (b : Check a) :
    (∑ i ∈ (pool w).S, (pool w).p i / b.rate) / ((b.K:ℝ)+1) ≤ 1/4 := by
  rw [← Finset.sum_div,div_div]
  have h := (rates w).count
  change (∑ i ∈ (pool w).S, (pool w).p i) / ((d.K:ℝ)+1) ≤ 1/4 at h
  exact (div_le_div_of_nonneg_left (Finset.sum_nonneg fun i hi => ((pool w).prob i hi).1)
    (by positivity) b.count).trans h

set_option maxHeartbeats 920000 in
noncomputable def master (b : Check a) (f : HitPaid.Paid (pool w)) (hf : f.F.card = d.t) :
    HitPlan.Master f (R (primes v) z) (primes v) a.k a.t a.e a.quota where
  rate := b.rate
  pos := b.pos
  le := b.le
  thin := fun i h => ((pool w).hi i h).trans b.thin
  a := b.A
  ha := b.ha
  hp := by
    intro i hi
    rw [div_mul_eq_mul_div,div_le_iff₀ b.pos]
    exact (price w i hi).trans b.hp
  hw := (by decide : 2 ≤ 3).trans (w.u.ht.trans w.u.hz)
  K := b.K
  j := b.j
  u := b.u
  hpow := b.hpow
  diag := by rw [hf]; exact b.diag
  B := b.B
  h := b.h
  s := b.s
  Y := (hi v)^2
  hR := SieveRough.bounded z (CleanScale.positive v) (CleanScale.tags v)
  gap := lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (CutoffPaid.size w.q))))) b.gap
  g := b.g
  N := b.N
  del := b.del
  hq := b.hq
  hB := b.hB
  hD := b.hD
  hbin := b.hbin
  hsmall := by rw [hf]; exact b.hsmall
  lower := by
    have hc : (primes v).card ≤ hi v :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (pow_nonneg b.pos.le _))
      (Nat.cast_nonneg _)) b.lower
  need := b.need
  count := rate w b

set_option maxHeartbeats 920000 in
theorem room (b : Check a) (f : HitPaid.Paid (pool w)) (hf : f.F.card = d.t) :
    HitPaid.Room f (d.target/8) a.ζ b.del := by
  have he : (pool w).R = d.target/8 := by
    change d.target / (family w).W.card * (family w).W.card / 8 = _
    have := Finset.card_pos.mpr (family w).nonempty
    rw [div_mul_cancel₀ _ (by positivity)]
  rw [HitPaid.Room,he,CleanScale.cap_eq w f hf,mass w]
  exact b.room

end RigidTwo.CleanMaster
end

/- Upstream section CleanPackage. -/
section
open scoped BigOperators Classical
open RigidTwo.CutoffMenu RigidTwo.PrimeStage RigidTwo.PaidFamily RigidTwo.CleanBatch
open RigidTwo.SieveBridge RigidTwo.SieveDyadic RigidTwo.SieveRadix RigidTwo.SieveRough

namespace RigidTwo.CleanPackage

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

set_option maxHeartbeats 920000 in
structure Test (d : Scalars X T Z U B H W) (s : Menu J) (A V v j : ℕ) (i : Fin J) where
  z : ℕ
  plan : CleanScale.Plan d v z
  atIndex : CleanScale.At plan s V i
  C : HitTorsion.Control d.V
  bands : CleanBand.Cover plan C
  master : CleanMaster.Check plan
  c : ℕ
  hc : CleanNeeds.limit s A i ≤ c
  bounds : CleanNeeds.Bounds d v j z plan.L (plan.lists+plan.loss) c
  window : ℕ
  lt : plan.m < plan.j
  max : plan.j ≤ d.qmax
  small : 1000 * Real.log plan.j ≤ Real.log X
  lower : 100 * Real.log 2 ≤ Real.log z / 3
  sep : 100 * Real.log X ≤ Real.log z
  cover : 23 * Real.log ((2:ℝ)^window * z) / (10 * Real.log X) + 1 ≤ (X:ℝ)^(1/200:ℝ)
  big : (hi v:ℝ)^4 ≤ 2^window * z
  loss : SieveMixBuild.price C (CleanNeeds.ceiling d) d.K plan.L plan.H
    plan.m plan.j d.s (hi v) plan.width z window ≤ plan.loss
  hz3 : 2 < z
  energy : (s.E i : ℝ)^2*plan.ε ≤ d.t
  budget : Symbols.Budget X d.t (hi v) z plan.width
    (CleanNeeds.ceiling d * SieveBridge.index plan.L c d.K) (plan.lists+plan.loss)

variable (b : Test d s A V v j w.q.k)

set_option maxHeartbeats 920000 in
theorem mixed :
    SieveMixBuild.price b.C (modulusD (family w)) (pool w).K b.plan.L b.plan.H
      b.plan.m b.plan.j (pool w).s (hi v) b.plan.width b.z b.window ≤ b.plan.loss := by
  refine le_trans ?_ b.loss
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ?_) (Real.sqrt_nonneg _)
  exact Nat.mul_le_mul_right _ (CutoffPaid.size w.q)

include w b in
set_option maxHeartbeats 920000 in
theorem package (hv : 0 < v) (ht : lo v ≤ (primes v).card*v^30) :
    Nonempty (SieveClosure.Package v j P) := by
  obtain ⟨f,hf⟩ := paid w
  have hn := (Nat.le_add_right _ _).trans (CleanNeeds.tags_count w b.bounds b.hc hv ht)
  letI : NeZero (modulusD (family w)) := ⟨(PaidModulus.positive _).ne'⟩
  refine ⟨{
    ι := ↥(family w).W
    κ := b.bands.κ
    d := modulusD (family w)
    G := pool w
    D := f
    m := b.plan.m
    J := b.plan.j
    L := b.plan.L
    H := b.plan.H
    k := b.plan.k
    t := b.plan.t
    V := d.V
    z := b.z
    c := b.c
    e := b.plan.e
    quota := b.plan.quota
    u := d.target/8
    s := CleanScale.scale w f hf b.plan b.atIndex b.bounds.hz hn
    rates := rates w
    C := b.C
    A := fun i => CleanBand.band w (b.bands.f i)
    M := CleanMaster.master w b.master f hf
    cover := b.bands.spans
    pureRoom := b.bands.room
    cutRoom := CleanMaster.room w b.master f hf
    pureFee := CleanBand.fee w b.bands
    needs := CleanNeeds.needs w b.bounds b.hc
    hz3 := b.hz3
    wide := by
      have hv : 0 < V := Nat.pos_of_mul_pos_left b.atIndex.bounds.hA
      exact (Nat.mul_le_mul_right _ (by decide : 16 ≤ 60)).trans
        (Nat.le_mul_of_pos_right _ hv)
    energy := b.energy.trans_eq (congrArg Nat.cast hf.symm)
    budget := b.budget.reduce hf.symm.le (Nat.mul_le_mul_right _ (CutoffPaid.size w.q)) le_rfl
    two := CutoffPool.two w.q w.ha
    div := dvd_mul_of_dvd_left (dvd_mul_right 60 (s.E w.q.k)) V
    B := b.plan.width
    n := b.window
    limits := ⟨b.bounds.hz,b.plan.hx,CleanScale.positive v,b.plan.rough,
      b.lt,b.max,b.small,b.lower,b.sep,b.cover,b.big⟩
    loss := mixed w b
  }⟩

end RigidTwo.CleanPackage
end

/- Upstream section CleanClosure. -/
section
open scoped BigOperators Classical
open RigidTwo.CutoffMenu RigidTwo.PrimeStage RigidTwo.PaidFamily RigidTwo.CleanBatch
open RigidTwo.SieveBridge RigidTwo.SieveDyadic RigidTwo.SieveRadix RigidTwo.SieveRough

open Filter RigidTwo.CutoffFiber

namespace RigidTwo.CleanClosure

set_option maxHeartbeats 920000 in
structure Input {J : ℕ} (s : Menu J) (A D D₀ v j : ℕ) (ε : ℝ) where
  X : ℕ
  T : ℕ
  Z : ℕ
  U : ℕ
  B : ℕ
  H : ℕ
  W : ℕ
  n : ℕ
  a : ℕ
  k : ℕ
  Y : ℝ
  d : Scalars X T Z U B H W
  width : d.D = D
  hy : 1 < Y
  hx : Y ≤ (X:ℝ)/Z
  hl : s.L^2 ≤ Z
  hk : 0 < k
  hw : (2^k)^(2^k)*X^2 ≤ W^k
  hh : H < B^n
  raw : CleanSupply.Raw X T Z U H
  mass : CleanSupply.feeAll X D₀ Z (2^a) Y +
    CutoffCarrier.feeAll X d.D Z d.j d.Y ε + (J:ℝ)*(n*d.N:ℕ) ≤ raw.I.card
  tests : ∀ i : Fin J, Nonempty (CleanPackage.Test d s A (2^a) v j i)

variable {J A D D₀ v j : ℕ} {s : Menu J} {ε : ℝ}

set_option maxHeartbeats 920000 in
theorem package (h : Input s A D D₀ v j ε)
    (ha : 2 ≤ A) (hd : 16 ≤ D₀) (hJ : 0 < J) (hε : 0 ≤ ε)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε)
    (hv : 0 < v) (ht : lo v ≤ (primes v).card*v^30)
    (P : ℕ) (hp : P = 1 ∨ P.Prime ∧ D₀ < P) : Nonempty (SieveClosure.Package v j P) := by
  obtain ⟨w⟩ := CleanBatch.select (d := h.d) (a := h.a) (ε := ε)
    h.raw ha h.hy h.hx (by omega : 2 ≤ D₀) hp h.hl (by rw [h.width]; exact hs)
    hε hJ h.mass h.hk h.hw h.hh
  obtain ⟨b⟩ := h.tests w.q.k
  exact CleanPackage.package w b hv ht

end RigidTwo.CleanClosure
end

/- Upstream section BoxClosure. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.CutoffMenu RigidTwo.PrimeStage

namespace RigidTwo.BoxClosure

set_option maxHeartbeats 850000 in
structure Frame {J : ℕ} (u : Menu J) (A D D₀ v j X T Z U K : ℕ) (ε N : ℝ) where
  B : ℕ
  H : ℕ
  W : ℕ
  n : ℕ
  a : ℕ
  k : ℕ
  Y : ℝ
  d : Scalars X T Z U B H W
  width : d.D = D
  hy : 1 < Y
  hx : Y ≤ (X:ℝ)/Z
  hl : u.L^2 ≤ Z
  hk : 0 < k
  hw : (2^k)^(2^k)*X^2 ≤ W^k
  hh : H < B^n
  room : X ≤ H * T^K
  mass : CleanSupply.feeAll X D₀ Z (2^a) Y +
    CutoffCarrier.feeAll X d.D Z d.j d.Y ε + (J:ℝ)*(n*d.N:ℕ) ≤ N
  tests : ∀ i : Fin J, Nonempty (CleanPackage.Test d u A (2^a) v j i)

set_option maxHeartbeats 850000 in
theorem input {J A D D₀ v j X T Z U K : ℕ} {u : Menu J} {ε N : ℝ}
    (f : Frame u A D D₀ v j X T Z U K ε N)
    (h : ∀ H : ℕ, X ≤ H*T^K →
      ∃ r : CleanSupply.Raw X T Z U H, N ≤ (r.I.card:ℝ)) :
    Nonempty (CleanClosure.Input u A D D₀ v j ε) := by
  obtain ⟨r,hr⟩ := h f.H f.room
  exact ⟨⟨X,T,Z,U,f.B,f.H,f.W,f.n,f.a,f.k,f.Y,f.d,f.width,f.hy,f.hx,f.hl,f.hk,f.hw,f.hh,
    r,f.mass.trans hr,f.tests⟩⟩

open RigidTwo.BoxDyadic RigidTwo.BoxPrime

set_option maxHeartbeats 850000 in
def PrimeMass : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ᶠ s : ℕ in atTop, ∃ᶠ m : ℕ in atTop, Lower c s m

set_option maxHeartbeats 850000 in
def Sizes (d K s : ℕ) (δ : ℝ) : Prop :=
  ∃ A D D₀ : ℕ, ∃ ε : ℝ, 2 ≤ A ∧ 16 ≤ D₀ ∧ 0 < ε ∧
    ∀ J : ℕ, 0 < J → ∃ t : ℕ, ∀ u : Menu J, (∀ i, t ≤ u.n i) →
      ∃ j : ℕ, ∀ᶠ m : ℕ in atTop, ∃ v : ℕ, m ≤ v ∧
        Nonempty (Frame u A D D₀ v j (X s m+1) (T s m) (Z s d m) (B s m) K ε
          (δ * X s m/bits s m))

set_option maxHeartbeats 850000 in
def Numerical : Prop := ∃ᶠ d : ℕ in atTop, ∃ K : ℕ,
    ∃ᶠ s : ℕ in atTop, Parameters s d ∧ ∀ δ : ℝ, 0 < δ → Sizes d K s δ

end RigidTwo.BoxClosure
end

/- Upstream section NumberBase. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.BoxDyadic

namespace RigidTwo.NumberBase

set_option maxHeartbeats 850000 in
def step (s m : ℕ) := 3*s*m
set_option maxHeartbeats 850000 in
def W (s m : ℕ) := 2^step s m
set_option maxHeartbeats 850000 in
def cap (s r m : ℕ) := W s m ^ (8*s-(r+4))
set_option maxHeartbeats 850000 in
def width (d : ℕ) := 2*d+2
set_option maxHeartbeats 850000 in
def N (s R m : ℕ) := X s m / (R*bits s m)
set_option maxHeartbeats 850000 in
noncomputable def P (s : ℕ) := 60000 * (s:ℝ)
set_option maxHeartbeats 850000 in
noncomputable def G (d : ℕ) := 1 + 20000 * (d:ℝ)

set_option maxHeartbeats 850000 in
structure Good (s d r : ℕ) extends Parameters s d where
  hr : 10 ≤ r
  margin : 2*d*(r+10) ≤ s

variable {s d r m : ℕ}

set_option maxHeartbeats 850000 in
theorem powers (s m : ℕ) :
    bits s m = 8*s*step s m ∧ X s m = W s m^(8*s) ∧ T s m = W s m^8 := by
  refine ⟨by unfold bits step; ring,?_,?_⟩
  · rw [X,W,← pow_mul]
    congr 1
    unfold bits step
    ring
  rw [T,W,← pow_mul]
  congr 1
  unfold smooth step
  ring

set_option maxHeartbeats 850000 in
theorem initial (p : Parameters s d) (hm : 0 < m) :
    1 < W s m ∧ 100 ≤ bits s m ∧ m ≤ step s m ∧ W s m ≤ X s m := by
  have hs := (widths p hm).1
  have hm' : m ≤ step s m := Nat.le_mul_of_pos_left _ (by omega : 0 < 3*s)
  refine ⟨one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show step s m ≠ 0 by omega),
    hs.trans (widths p hm).2.2.1,hm',?_⟩
  rw [(powers s m).2.1]
  exact Nat.le_self_pow (by omega) _

set_option maxHeartbeats 850000 in
theorem compare (p : Parameters s d) (hm : 0 < m) :
    W s m^2 ≤ Z s d m ∧ W s m*Z s d m ≤ X s m ∧
    X s m+1 < Z s d m ^ (width d + 1) ∧ X s m + 1 ≤ Z s d m * 2^bits s m ∧
    X s m+1 ≤ T s m ^ (2^s) := by
  obtain ⟨hw,hl,_,_⟩ := initial p hm
  obtain ⟨_,_,hZ,_⟩ := lengths p m
  have hd := p.big
  have hsd := p.wide
  have hs : 1 < s := by omega
  have ht := (powers s m).1
  have h1 : step s m*2 ≤ bits s m/d := by
    rw [Nat.le_div_iff_mul_le (by omega),ht]
    nlinarith [Nat.mul_le_mul_right (step s m) hsd]
  have h2 : step s m + bits s m/d ≤ bits s m := by
    have : bits s m/d ≤ bits s m/2 := Nat.div_le_div_left (by omega) (by decide)
    omega
  have hz : W s m^2 ≤ Z s d m := by
    rw [W,← pow_mul]; exact Nat.pow_le_pow_right (by decide) h1
  have hz' : 2 ≤ Z s d m := by
    have := (Nat.pow_lt_pow_right hw (by decide : 1 < 2))
    rw [pow_one] at this
    omega
  have hx : X s m+1 ≤ 2^(bits s m+1) := by
    rw [X,pow_succ]
    have := Nat.one_le_pow (bits s m) 2 (by decide)
    omega
  refine ⟨hz,?_,?_,?_,?_⟩
  · rw [W,Z,← pow_add]; exact Nat.pow_le_pow_right (by decide) h2
  · refine hx.trans_lt ?_
    rw [Z,← pow_mul,width]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  · refine hx.trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hz'
  refine hx.trans ?_
  rw [T,← pow_mul]
  have hh := (widths p hm).2.1
  have hp := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := s)) (by omega :
    0 < smooth s m)
  rw [(lengths p m).1] at hp
  exact Nat.pow_le_pow_right (by decide) hp

set_option maxHeartbeats 850000 in
theorem gap (p : Good s d r) (hm : 0 < m) :
    0 < cap s r m ∧ cap s r m ≤ X s m ∧ cap s r m < (W s m^2)^(8*s) ∧
    W s m^r * (W s m * W s m^2 * cap s r m) * W s m = X s m ∧
    W s m * (T s m * cap s r m) ≤ X s m ∧
    X s m + 1 ≤ cap s r m * T s m^(r+4) := by
  have hw := (initial p.toParameters hm).1
  have hp : 0 < W s m := by omega
  have hh : r+4 ≤ 8*s := by
    have := Nat.le_mul_of_pos_left (r+10) (by have := p.big; omega : 0 < 2*d)
    have := p.margin
    omega
  have hr := p.hr
  obtain ⟨_,hx,ht⟩ := powers s m
  rw [hx,ht,cap,← pow_mul,← pow_mul]
  refine ⟨by positivity,Nat.pow_le_pow_right hp (by omega),
    Nat.pow_lt_pow_right hw (by omega),?_,?_,?_⟩
  · rw [← pow_succ',← pow_add,← pow_add,← pow_succ]
    congr 1; omega
  · rw [← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right hp (by omega)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right hw (by omega)

end RigidTwo.NumberBase
end

/- Upstream section NumberFloor. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.BoxDyadic RigidTwo.NumberBase

namespace RigidTwo.NumberFloor

variable {x a s d m R : ℕ}

set_option maxHeartbeats 650000 in
theorem div (ha : 0 < a) (hx : 2*a ≤ x) :
    (x:ℝ)/(2*a) ≤ (↑(x/a:ℕ):ℝ) ∧ (↑(x/a:ℕ):ℝ) ≤ (x:ℝ)/a := by
  have hh : x ≤ x / a * (2*a) := by
    have := Nat.mod_lt x ha
    have := Nat.div_add_mod x a
    have hf : 2 ≤ x/a := (Nat.le_div_iff_mul_le ha).mpr hx
    nlinarith
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact ⟨by exact_mod_cast hh,by exact_mod_cast Nat.div_mul_le_self x a⟩

set_option maxHeartbeats 650000 in
theorem growth (p : Parameters s d) (c : ℝ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, c * (bits s m:ℝ)^k ≤ W s m := by
  filter_upwards [SieveDyadic.dominates (c * (↑(24*s*s:ℕ):ℝ)^k) k,
    eventually_ge_atTop 1] with m he hm
  obtain ⟨_,_,hs,_⟩ := initial p hm
  rw [bits,Nat.cast_mul,mul_pow,← mul_assoc,W,Nat.cast_pow,Nat.cast_ofNat]
  exact he.trans (pow_le_pow_right₀ (by norm_num) hs)

set_option maxHeartbeats 650000 in
theorem sizes (p : Parameters s d) (hr : 0 < R) :
    ∀ᶠ m : ℕ in atTop, 0 < N s R m ∧
      (X s m:ℝ) ≤ 2*(R:ℝ)*bits s m*N s R m ∧
      (N s R m:ℝ)*R*bits s m ≤ X s m := by
  filter_upwards [growth p (2*R) 1,eventually_ge_atTop 1] with m h hm
  obtain ⟨_,hl,_,hx⟩ := initial p hm
  rw [pow_one] at h
  have hu : 2*(R*bits s m) ≤ X s m := by
    rw [← mul_assoc]
    exact (by exact_mod_cast h : 2*R*bits s m ≤ W s m).trans hx
  have ha : 0 < R * bits s m := Nat.mul_pos hr (by omega)
  obtain ⟨h1,h2⟩ := div ha hu
  rw [div_le_iff₀ (by positivity),Nat.cast_mul] at h1
  rw [le_div_iff₀ (by positivity),Nat.cast_mul] at h2
  refine ⟨Nat.div_pos (by omega) ha,?_,?_⟩
  unfold N
  · linarith only [h1]
  · unfold N; linarith only [h2]

set_option maxHeartbeats 650000 in
theorem price (p : Parameters s d) (hm : 0 < m) :
    1+Real.log (↑(X s m+1:ℕ):ℝ) ≤ 2*bits s m ∧
    PrimeCharge.fee (X s m+1) (W s m) ≤ P s*X s m/bits s m ∧
    1+(bits s m:ℝ)*(7056/Real.log (Z s d m)) ≤ G d := by
  obtain ⟨hw,hl,_,hx⟩ := initial p hm
  obtain ⟨_,_,hj,_⟩ := lengths p m
  have hh : (1:ℝ) ≤ X s m := by exact_mod_cast (show 1 ≤ X s m by omega)
  have he : (100:ℝ) ≤ bits s m := by exact_mod_cast hl
  have hb : (0:ℝ) < bits s m := by linarith
  have ht := Real.log_pos (by exact_mod_cast hw : (1:ℝ) < W s m)
  have hz := Real.log_pos (by exact_mod_cast (show 1 < Z s d m by
    have := (NumberBase.compare p hm).1
    nlinarith) : (1:ℝ) < Z s d m)
  have h2 := SieveDyadic.log_bounds
  have hlog : Real.log (X s m) = (bits s m:ℝ)*Real.log 2 := by
    rw [X,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  have hW : Real.log (X s m) = (8*(s:ℝ))*Real.log (W s m) := by
    rw [(powers s m).2.1,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hZ : Real.log (X s m) = (d:ℝ)*Real.log (Z s d m) := by
    rw [show X s m = Z s d m ^ d by rw [X,Z,← pow_mul,hj],Nat.cast_pow,Real.log_pow]
  have hx' : (↑(X s m+1:ℕ):ℝ) ≤ 2*X s m := by push_cast; linarith
  have hi : (bits s m:ℝ)/2 ≤ Real.log (X s m) := by
    rw [hlog]; linarith only [mul_le_mul_of_nonneg_left h2.1 hb.le]
  refine ⟨?_,?_,?_⟩
  · have hu := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) (by linarith)] at hu
    linarith only [hu,hlog,he,h2.2,mul_le_mul_of_nonneg_left h2.2 hb.le]
  · rw [PrimeCharge.fee,P,div_le_div_iff₀ ht hb]
    have hu := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (X s m))
    rw [hW] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hx' hb.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (mul_nonneg (Nat.cast_nonneg (X s m)) ht.le)]
  rw [G,add_le_add_iff_left,← mul_div_assoc,div_le_iff₀ hz]
  rw [hZ] at hi
  linarith only [hi,hb]

end RigidTwo.NumberFloor
end
