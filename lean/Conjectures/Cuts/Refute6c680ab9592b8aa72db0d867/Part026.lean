import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part025
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.FieldSimp

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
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

/- Adapted from BPSW.SieveLowPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.SieveDyadic BPSW.SieveLow BPSW.SieveShift

namespace BPSW.SieveLowPrice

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

end BPSW.SieveLowPrice
end

/- Adapted from BPSW.SieveMass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.SieveMean BPSW.SieveProfile BPSW.SievePhi

namespace BPSW.SieveMass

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

end BPSW.SieveMass
end

/- Adapted from BPSW.SieveReady in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SievePrimitive BPSW.SieveMain
open BPSW.SieveRaw BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample
open BPSW.SieveBands BPSW.SieveMean BPSW.SievePoint BPSW.SieveChoice
open BPSW.SieveProfile

namespace BPSW.SieveReady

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

end BPSW.SieveReady
end

/- Adapted from BPSW.SieveConfigured in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SieveDyadic BPSW.SieveRadix BPSW.SievePolynomial
open BPSW.MasterCrt BPSW.SieveCrt BPSW.SieveMean BPSW.SieveSample
open BPSW.HitDesign BPSW.MasterAverage

namespace BPSW.SieveConfigured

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

end BPSW.SieveConfigured
end

/- Adapted from BPSW.SieveBridgeCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SieveDyadic BPSW.SieveMean BPSW.SieveRadix

namespace BPSW.SieveBridgeCount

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

end BPSW.SieveBridgeCount
end

/- Adapted from BPSW.SieveTorsion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.SieveTorsion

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

end BPSW.SieveTorsion
end

/- Adapted from BPSW.SieveBridge in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveMean
open BPSW.MasterCrt BPSW.HitDesign BPSW.MasterAverage BPSW.SieveSample

namespace BPSW.SieveBridge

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

end BPSW.SieveBridge
end

/- Adapted from BPSW.SieveMixFee in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.TestSpectrum BPSW.WordRange

namespace BPSW.SieveMixFee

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

end BPSW.SieveMixFee
end

/- Adapted from BPSW.SieveMixBuild in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt BPSW.HitDesign BPSW.HitTorsion BPSW.SieveRough BPSW.SieveMixFee

namespace BPSW.SieveMixBuild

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

end BPSW.SieveMixBuild
end

/- Adapted from BPSW.SieveClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.HitDesign BPSW.HitPaid BPSW.HitUniform BPSW.HitTorsion BPSW.HitJoint
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRough BPSW.SieveMixBuild
open BPSW.WordRange BPSW.TestSpectrum BPSW.CutSample

namespace BPSW.SieveClosure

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
  needs : Needs G v j P z s.E L (s.n+s.z) c
  two : ∀ p ∈ G.S, 2 ^ (p-1).factorization 2 ∣ s.E
  div : 60 ∣ s.A
  B : ℕ
  n : ℕ
  limits : Limits G m J (hi v) B z n
  loss : SieveMixBuild.price C d G.K L H m J G.s (hi v) B z n ≤ s.z

set_option maxHeartbeats 850000 in
theorem finish {v j P : ℕ} (h : Law.{0} v j P) (hlo : 13 ≤ lo v) (p : Package v j P) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  letI := p.fi
  letI := p.fk
  letI := p.hd
  letI : Nonempty p.ι := p.D.nonempty.to_subtype.map Subtype.val
  letI : ∀ a, NeZero (R (primes v) p.z a) := nonzero _ _
  have ht (a : ℕ) (ha : a ∈ primes v) : 13 < a ∧ a ≤ hi v ∧ p.G.X < a := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
    exact ⟨hlo.trans_lt hl,hu,p.needs.hX.trans_lt hl⟩
  have hc : (primes v).card ≤ hi v :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  obtain ⟨U,hu,hf⟩ := SieveMixBuild.build p.C p.limits
    (fun a ha => ⟨(by decide : 1 < 13).trans (ht a ha).1,(ht a ha).2.1⟩) hc p.loss
  have hs := (h p.G p.s.A p.D.hd p.needs).trans
    (SieveSample.chance_ready p.s p.needs.disj p.two p.div p.needs.hz ht)
  exact HitPlan.not_correct_ss p.s p.rates p.C U p.A p.M
    ⟨p.cover,p.pureRoom,hu,p.cutRoom,p.pureFee,hf,hs⟩

set_option maxHeartbeats 850000 in
theorem not_correct_ss {D j : ℕ} (hD : 16 ≤ D)
    (h : ∃ᶠ v : ℕ in atTop, ∀ P : ℕ, (P = 1 ∨ P.Prime ∧ D < P) → P ≤ cut v →
      Nonempty (Package v j P)) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  obtain ⟨v,hv,hs,hh⟩ := (h.and_eventually ((SieveBridge.supply.{0} hD j).and
    (eventually_ge_atTop 13))).exists
  obtain ⟨P,hP,hp,hl⟩ := hs
  obtain ⟨p⟩ := hv P hP hp
  have he : 4 ≤ v^8 := (by omega : 4 ≤ v).trans
    (le_self_pow₀ (by omega : 1 ≤ v) (by decide : (8:ℕ) ≠ 0))
  exact finish hl ((by decide : 13 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) he)) p

end BPSW.SieveClosure
end

/- Adapted from BPSW.CleanNeeds in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

namespace BPSW.CleanNeeds

variable {J Z n A X T B H W U P V v j z L N c : ℕ} {s : Menu J}
    {d : Scalars X T Z U B H W} (w : Ready d s A n P V)

set_option maxHeartbeats 920000 in
def ceiling (d : Scalars X T Z U B H W) := 40*X^(CutoffPaid.count d)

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
  size : 2*N*units (ceiling d) L c d.K v ≤ lo v
  rough : 8*hi v*units (ceiling d) L c d.K v ≤ z*lo v

set_option maxHeartbeats 920000 in
theorem needs (b : Bounds d v j z L N c) (hc : limit s A w.q.k ≤ c) :
    Needs (pool w) v j P z (s.E w.q.k) L N c := by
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
  exact tag_count (needs w b hc) hv ht

end BPSW.CleanNeeds
end

/- Adapted from BPSW.CleanScale in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

namespace BPSW.CleanScale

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

end BPSW.CleanScale
end

/- Adapted from BPSW.CleanBand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

open BPSW.HitDesign BPSW.WordRange

namespace BPSW.CleanBand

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

end BPSW.CleanBand
end

/- Adapted from BPSW.CleanMaster in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

namespace BPSW.CleanMaster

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

end BPSW.CleanMaster
end

/- Adapted from BPSW.CleanPackage in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

namespace BPSW.CleanPackage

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
    two := CutoffPool.two w.q w.ha
    div := dvd_mul_of_dvd_left (dvd_mul_right 60 (s.E w.q.k)) V
    B := b.plan.width
    n := b.window
    limits := ⟨b.bounds.hz,b.plan.hx,CleanScale.positive v,b.plan.rough,
      b.lt,b.max,b.small,b.lower,b.sep,b.cover,b.big⟩
    loss := mixed w b
  }⟩

end BPSW.CleanPackage
end

/- Adapted from BPSW.CleanClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.CutoffMenu BPSW.PrimeStage BPSW.PaidFamily BPSW.CleanBatch
open BPSW.SieveBridge BPSW.SieveDyadic BPSW.SieveRadix BPSW.SieveRough

open Filter BPSW.CutoffFiber

namespace BPSW.CleanClosure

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
    h.raw ha h.hy h.hx (by omega : 5 ≤ D₀) hp h.hl (by rw [h.width]; exact hs)
    hε hJ h.mass h.hk h.hw h.hh
  obtain ⟨b⟩ := h.tests w.q.k
  exact CleanPackage.package w b hv ht

set_option maxHeartbeats 920000 in
theorem not_correct_ss (ha : 2 ≤ A) (D : ℕ) (hd : 16 ≤ D₀) (hε : 0 < ε)
    (h : ∀ J : ℕ, 0 < J → ∃ u : ℕ, ∀ s : Menu J, (∀ i, u ≤ s.n i) →
      ∃ j : ℕ, ∃ᶠ v : ℕ in atTop, Nonempty (Input s A D D₀ v j ε)) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  obtain ⟨J,hJ,hmenu⟩ := CutoffMenu.exists_menu A D hε
  obtain ⟨u,hu⟩ := h J hJ
  obtain ⟨s,hmin,hs⟩ := hmenu u
  obtain ⟨j,hj⟩ := hu s hmin
  apply SieveClosure.not_correct_ss (j := j) hd
  refine (hj.and_eventually (SieveBridgeCount.count.and (eventually_ge_atTop 1))).mono ?_
  rintro v ⟨⟨b⟩,ht,hv⟩ P hp _
  exact package b ha hd hJ hε.le hs hv ht P hp

end BPSW.CleanClosure
end

/- Adapted from BPSW.BoxClosure in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.CutoffMenu BPSW.PrimeStage

namespace BPSW.BoxClosure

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

open BPSW.BoxDyadic BPSW.BoxPrime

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

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : PrimeMass) (hn : Numerical) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement := by
  obtain ⟨c,hc,hp⟩ := h
  obtain ⟨d₀,hd₀⟩ := BoxRate.small c hc
  obtain ⟨d,⟨K,hK⟩,hd⟩ := (hn.and_eventually (eventually_ge_atTop d₀)).exists
  obtain ⟨s₀,hs₀⟩ := hd₀ d hd K
  obtain ⟨s,⟨p,hδ⟩,hm,hs⟩ := (hK.and_eventually (hp.and (eventually_ge_atTop s₀))).exists
  have ht : 100 ≤ s := by have := p.big; have := p.wide; omega
  obtain ⟨A,D,D₀,ε,ha,hD,hε,hw⟩ := hδ _ (eta_pos ht hc)
  apply CleanClosure.not_correct_ss ha D hD hε
  intro J hJ
  obtain ⟨t,hu⟩ := hw J hJ
  refine ⟨t,?_⟩
  intro u htu
  obtain ⟨j,hj⟩ := hu u htu
  refine ⟨j,frequently_atTop.mpr ?_⟩
  intro M
  obtain ⟨m,hl,hr,⟨v,hv,⟨f⟩⟩,hM⟩ :=
    (hm.and_eventually ((BoxPrime.eventual p hc (hs₀ s hs)).and
      (hj.and (eventually_ge_atTop M)))).exists
  exact ⟨v,hM.trans hv,input f (hr hl)⟩

end BPSW.BoxClosure
end

/- Adapted from BPSW.NumberBase in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic

namespace BPSW.NumberBase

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

end BPSW.NumberBase
end

/- Adapted from BPSW.NumberFloor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.NumberFloor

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

end BPSW.NumberFloor
end

/- Adapted from BPSW.NumberFee in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NumberFee

set_option maxHeartbeats 600000 in
theorem bound {ℓ x W D D₀ Z J n N : ℕ} {P Γ ε δ : ℝ}
    (hℓ : 0 < ℓ) (hx : 1 ≤ x) (hW : 1 < W) (hWZ : W ≤ Z)
    (hδ : 0 < δ) (hε : 0 < ε) (hP : 0 < P) (_hΓ : 1 ≤ Γ) (hD₀ : 0 < D₀)
    (hlog : 1 + Real.log (↑(x+1 : ℕ) : ℝ) ≤ 2*(ℓ : ℝ))
    (hfee : PrimeCharge.fee (x+1) W ≤ P*x/ℓ)
    (hband : 1 + (ℓ : ℝ)*(3528 / Real.log Z) ≤ Γ)
    (hDfee : 2*P/(D₀ : ℝ) ≤ δ/8) (hcut : P*(2 : ℝ)^D*ε*Γ^D ≤ δ/8)
    (hpack : (J : ℝ)*(n*N : ℕ) ≤ δ/8*x/ℓ)
    (hroom : 128*(ℓ : ℝ)^2 ≤ δ*W) :
    CleanSupply.feeAll (x+1) D₀ Z W W + CutoffCarrier.feeAll (x+1) D Z ℓ W ε +
      (J : ℝ)*(n*N : ℕ) ≤ δ*x/ℓ := by
  have hℓ₀ : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hℓ₁ : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hx₀ : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hW₀ : (0 : ℝ) < W := Nat.cast_pos.mpr (by omega)
  have hD₀' : (0 : ℝ) < D₀ := Nat.cast_pos.mpr hD₀
  have hX : (↑(x+1 : ℕ) : ℝ) ≤ 2*(x : ℝ) := by
    push_cast
    linarith
  have hclean : 2 * (PrimeCharge.fee (x+1) W / (D₀ : ℝ)) ≤ δ/8*x/ℓ := by
    calc
      _ ≤ 2 * ((P*x/ℓ)/ (D₀ : ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hfee hD₀'.le) (by norm_num)
      _ = (2*P/(D₀ : ℝ))*((x : ℝ)/ℓ) := by ring
      _ ≤ (δ/8)*((x : ℝ)/ℓ) := mul_le_mul_of_nonneg_right hDfee (by positivity)
      _ = _ := by ring
  have hsquare : 4*(↑(x+1 : ℕ) : ℝ)/Z ≤ 8*(x : ℝ)/W := by
    calc
      _ ≤ 4*(↑(x+1 : ℕ) : ℝ)/W := div_le_div_of_nonneg_left
        (by positivity) hW₀ (Nat.cast_le.mpr hWZ)
      _ ≤ 4*(2*(x : ℝ))/W :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) hW₀.le
      _ = _ := by ring
  have hlow :
      2*(↑(x+1 : ℕ) : ℝ)*((1 + Real.log (↑(x+1 : ℕ) : ℝ))/W) ≤ 8*(x : ℝ)*ℓ/W := by
    calc
      _ ≤ 2*(↑(x+1 : ℕ) : ℝ)*((2*(ℓ : ℝ))/W) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hW₀.le) (by positivity)
      _ ≤ 2*(2*(x : ℝ))*((2*(ℓ : ℝ))/W) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) (by positivity)
      _ = _ := by ring
  have hrest :
      4*(↑(x+1 : ℕ) : ℝ)/Z +
        2*(↑(x+1 : ℕ) : ℝ)*((1 + Real.log (↑(x+1 : ℕ) : ℝ))/W) ≤ δ/8*x/ℓ := by
    have hwide : 128*(ℓ : ℝ)^2/W ≤ δ := (div_le_iff₀ hW₀).mpr hroom
    calc
      _ ≤ 8*(x : ℝ)/W + 8*(x : ℝ)*ℓ/W := add_le_add hsquare hlow
      _ ≤ 8*(x : ℝ)*ℓ/W + 8*(x : ℝ)*ℓ/W := by
        exact add_le_add
          (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hℓ₁) hW₀.le) le_rfl
      _ = (128*(ℓ : ℝ)^2/W)*((x : ℝ)/ℓ)/8 := by
        field_simp [hℓ₀.ne', hW₀.ne']
        ring
      _ ≤ δ*((x : ℝ)/ℓ)/8 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwide (by positivity)) (by norm_num)
      _ = _ := by ring
  have hcutoff : CutoffCarrier.feeAll (x+1) D Z ℓ W ε ≤ δ/8*x/ℓ := by
    have hZ₁ : (1 : ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
    have hband₀ : 0 ≤ 1 + (ℓ : ℝ)*(3528 / Real.log Z) := by
      have := Real.log_pos hZ₁
      positivity
    have hPF : 0 ≤ P*x/ℓ*(2 : ℝ)^D :=
      mul_nonneg (div_nonneg (mul_nonneg hP.le hx₀) hℓ₀.le) (by positivity)
    unfold CutoffCarrier.feeAll
    calc
      _ ≤ (P*x/ℓ*(2 : ℝ)^D) * (ε * (1 + (ℓ : ℝ)*(3528 / Real.log Z))^D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfee (by positivity)) (by positivity)
      _ ≤ (P*x/ℓ*(2 : ℝ)^D) * (ε * Γ^D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hband₀ hband D) hε.le) hPF
      _ = (P*(2 : ℝ)^D*ε*Γ^D)*((x : ℝ)/ℓ) := by ring
      _ ≤ (δ/8)*((x : ℝ)/ℓ) := mul_le_mul_of_nonneg_right hcut (by positivity)
      _ = _ := by ring
  unfold CleanSupply.feeAll
  have htotal : 0 ≤ δ*x/ℓ := div_nonneg (mul_nonneg hδ.le hx₀) hℓ₀.le
  rw [show δ/8*x/ℓ = (δ*x/ℓ)/8 by ring] at hclean hrest hcutoff hpack
  linarith only [hclean, hrest, hcutoff, hpack, htotal]

set_option maxHeartbeats 600000 in
theorem choose {δ P Γ : ℝ} (hδ : 0 < δ) (hP : 0 < P) (hΓ : 1 ≤ Γ) (D : ℕ) :
    ∃ (D₀ : ℕ) (ε : ℝ), 16 ≤ D₀ ∧ 0 < ε ∧
      2*P/(D₀ : ℝ) ≤ δ/8 ∧ P*(2 : ℝ)^D*ε*Γ^D ≤ δ/8 := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max 16 (16*P/δ))
  have hD₁ : (16 : ℝ) < D₀ := (le_max_left _ _).trans_lt hD₀
  have hD₂ : 16*P/δ < (D₀ : ℝ) := (le_max_right _ _).trans_lt hD₀
  have hDpos : 0 < (D₀ : ℝ) := by linarith
  let C := P*(2 : ℝ)^D*Γ^D
  have hC : 0 < C := by
    have hΓ₀ : 0 < Γ := by linarith
    dsimp [C]
    exact mul_pos (mul_pos hP (by positivity)) (pow_pos hΓ₀ _)
  let ε := δ/(8*C)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hfee : 2*P/(D₀ : ℝ) ≤ δ/8 := by
    apply (div_le_iff₀ hDpos).mpr
    have h := (div_le_iff₀ hδ).mp hD₂.le
    linarith
  refine ⟨D₀, ε, by exact_mod_cast hD₁.le, hε, hfee, ?_⟩
  calc
    _ = C * ε := by dsimp [C]; ring
    _ = δ/8 := by
      dsimp [ε]
      field_simp [hC.ne']
    _ ≤ _ := le_rfl

end BPSW.NumberFee
end

/- Adapted from BPSW.NumberFrame in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.CutoffMenu

namespace BPSW.NumberFrame

variable {s d r m J : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def cost (s d D₀ J R m : ℕ) (ε : ℝ) :=
  CleanSupply.feeAll (X s m+1) D₀ (Z s d m) (W s m) (W s m) +
    CutoffCarrier.feeAll (X s m+1) (width d) (Z s d m) (bits s m) (W s m) ε +
    (J:ℝ) * (8*s*N s R m : ℕ)

set_option maxHeartbeats 850000 in
theorem pack {R : ℕ} {δ : ℝ} (p : Parameters s d)
    (hδ : 0 < δ) (hr : 0 < R) (h : (J:ℝ)*(↑(8*s:ℕ):ℝ) ≤ δ/8*R) :
    ∀ᶠ m : ℕ in atTop, (J:ℝ)*(8*s*N s R m : ℕ) ≤ δ/8*X s m/bits s m := by
  filter_upwards [sizes p hr,eventually_ge_atTop 1] with m hh hm
  have hl := (initial p hm).2.1
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < bits s m by omega)),Nat.cast_mul]
  have hu := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (N s R m:ℝ)*bits s m)
  have he := mul_le_mul_of_nonneg_left hh.2.2 (by positivity : 0 ≤ δ/8)
  linarith only [hu,he]

set_option maxHeartbeats 850000 in
theorem choose {δ : ℝ} (p : Parameters s d) (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∃ ε : ℝ, 16 ≤ D₀ ∧ 0 < ε ∧ ∀ J : ℕ, ∃ R : ℕ, 0 < R ∧
      ∀ᶠ m : ℕ in atTop, cost s d D₀ J R m ε ≤ δ*X s m/bits s m := by
  have hs : 0 < s := by have := p.wide; have := p.big; omega
  have hp : 0 < P s := by unfold P; positivity
  have hg : 1 ≤ G d := le_add_of_nonneg_right (by positivity)
  obtain ⟨D₀,ε,hd,hε,hD,he⟩ := NumberFee.choose hδ hp hg (width d)
  refine ⟨D₀,ε,hd,hε,?_⟩
  intro J
  obtain ⟨R,hR⟩ := exists_nat_gt ((J:ℝ)*(↑(8*s:ℕ):ℝ)/(δ/8))
  have hr : 0 < R := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hR)
  rw [div_lt_iff₀ (by positivity),mul_comm _ (δ/8)] at hR
  refine ⟨R,hr,?_⟩
  filter_upwards [pack p hδ hr hR.le,growth p (128/δ) 2,
    eventually_ge_atTop 1] with m hn hl hm
  obtain ⟨hw,hb,_,hx⟩ := initial p hm
  have hz : W s m ≤ Z s d m :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (NumberBase.compare p hm).1
  obtain ⟨hlog,hfee,hband⟩ := price p hm
  have hu := Real.log_pos (by exact_mod_cast (show 1 < Z s d m by omega) : (1:ℝ) < Z s d m)
  rw [div_mul_eq_mul_div,div_le_iff₀ hδ,mul_comm _ δ] at hl
  exact NumberFee.bound (by omega : 0 < bits s m) (by omega : 1 ≤ X s m) hw hz
    hδ hε hp hg (by omega : 0 < D₀) hlog hfee
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by norm_num : (3528:ℝ) ≤ 7056) hu.le)
      (Nat.cast_nonneg _))).trans hband) hD he hn hl

end BPSW.NumberFrame
end

/- Adapted from BPSW.NumberOuter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.CutoffMenu
open BPSW.BoxClosure

namespace BPSW.NumberOuter

variable {s d r m A J R : ℕ}

set_option maxHeartbeats 850000 in
abbrev Numbers (s d r m : ℕ) :=
  PrimeStage.Scalars (X s m+1) (T s m) (Z s d m) (BoxDyadic.B s m)
    (W s m^2) (cap s r m) (W s m)

set_option maxHeartbeats 850000 in
structure Family (s d r R A v j m : ℕ) (u : Menu J) where
  data : Numbers s d r m
  width_eq : data.D = width d
  N_eq : data.N = N s R m
  j_eq : data.j = bits s m
  Y_eq : data.Y = W s m
  tests : ∀ i : Fin J, Nonempty (CleanPackage.Test data u A (W s m) v j i)

set_option maxHeartbeats 850000 in
theorem spread (p : Parameters s d) :
    ∀ᶠ m : ℕ in atTop, (2^(32*s))^(2^(32*s))*(X s m+1)^2 ≤ W s m^(32*s) := by
  filter_upwards [eventually_ge_atTop ((2^(32*s))^(2^(32*s))*4),
    eventually_ge_atTop 1] with m hh hm
  obtain ⟨hw,_,hl,hx⟩ := initial p hm
  have he : m ≤ X s m := (Nat.lt_two_pow_self (n := m)).le.trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans hx)
  have hr : W s m^(32*s) = (X s m)^4 := by
    rw [(powers s m).2.1,← pow_mul]
    congr 1; ring
  rw [hr]
  have hu : X s m+1 ≤ 2*X s m := by omega
  calc
    _ ≤ (2^(32*s))^(2^(32*s))*(2*X s m)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
    _ = ((2^(32*s))^(2^(32*s))*4)*(X s m)^2 := by rw [mul_pow,← mul_assoc]; rfl
    _ ≤ (X s m)^2*(X s m)^2 := Nat.mul_le_mul_right _
      (hh.trans (he.trans (Nat.le_self_pow (by decide) _)))
    _ = _ := by rw [← pow_add]

set_option maxHeartbeats 850000 in
def Task (s d r : ℕ) : Prop :=
  ∃ A : ℕ, 2 ≤ A ∧ ∀ R : ℕ, 0 < R → ∃ t : ℕ, ∀ J : ℕ, ∀ u : Menu J,
    (∀ i, t ≤ u.n i) → ∃ j : ℕ, ∀ᶠ m : ℕ in atTop,
      ∃ v : ℕ, m ≤ v ∧ Nonempty (Family s d r R A v j m u)

set_option maxHeartbeats 850000 in
theorem sizes (p : Good s d r) (ht : Task s d r) (δ : ℝ) (hδ : 0 < δ) :
    Sizes d (r+4) s δ := by
  obtain ⟨A,hA,hR⟩ := ht
  obtain ⟨D₀,ε,hD,hε,h⟩ := NumberFrame.choose p.toParameters hδ
  refine ⟨A,width d,D₀,ε,hA,hD,hε,?_⟩
  intro J _
  obtain ⟨R,hr,hc⟩ := h J
  obtain ⟨t,hu⟩ := hR R hr
  refine ⟨t,?_⟩
  intro u ht'
  obtain ⟨j,hj⟩ := hu J u ht'
  refine ⟨j,?_⟩
  filter_upwards [hj,hc,spread p.toParameters,eventually_ge_atTop (u.L^2),
    eventually_ge_atTop 1] with m hf hm hw hl hm'
  obtain ⟨v,hv,⟨b⟩⟩ := hf
  obtain ⟨hW,_,he,_⟩ := initial p.toParameters hm'
  obtain ⟨hz,hx,_⟩ := NumberBase.compare p.toParameters hm'
  have hg := gap p hm'
  have hL : u.L^2 ≤ Z s d m := (hl.trans (Nat.lt_two_pow_self (n := m)).le).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hz))
  have hs : 0 < s := by have := p.big; have := p.wide; omega
  have hZ : 0 < Z s d m := lt_of_lt_of_le (by positivity) hz
  refine ⟨v,hv,⟨⟨W s m^2,cap s r m,W s m,8*s,step s m,32*s,W s m,b.data,
    b.width_eq,by exact_mod_cast hW,?_,hL,by positivity,hw,hg.2.2.1,hg.2.2.2.2.2,?_,b.tests⟩⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hx.trans (Nat.le_succ _)
  rw [b.width_eq,b.j_eq,b.Y_eq,b.N_eq]
  exact hm

end BPSW.NumberOuter
end

/- Adapted from BPSW.NumberOverlap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor

namespace BPSW.NumberOverlap

variable {s d r m R : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def factor (d R : ℕ) : ℝ := 64*(1+8*R*(2:ℝ)^width d)
set_option maxHeartbeats 850000 in
noncomputable def payment (s d R m : ℕ) : ℝ := factor d R * (2*(bits s m:ℝ))^2

set_option maxHeartbeats 850000 in
theorem product (p : Good s d r) (hr : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      16*(↑(W s m^r:ℕ):ℝ)*((W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m) ≤ N s R m := by
  filter_upwards [sizes p.toParameters hr,growth p.toParameters (32*R) 1,
    eventually_ge_atTop 1] with m hh hw hm
  have he := (gap p hm).2.2.2.1
  have hx : (↑(W s m^r:ℕ):ℝ)*((W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m)*W s m =
      X s m := by exact_mod_cast he
  rw [pow_one] at hw
  have hu := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) (N s R m))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr
    (show 0 < W s m by have := (initial p.toParameters hm).1; omega) : (0:ℝ) < W s m)
  linarith only [hx,hh.2.1,hu]

set_option maxHeartbeats 850000 in
private theorem join {w b H t U z h R n c : ℝ}
    (ht : 1 ≤ t) (hw : 0 ≤ w*b*H) (hp : 16*t*(w*b*H) ≤ n)
    (hu : U ≤ 2*z) (hU : 0 ≤ U) (hz : z ≤ 2*R*(h/2)*n)
    (hh : 1 ≤ h) (hl : 1 + Real.log c ≤ h) (hc : w/c ≤ 1) (hn : 0 ≤ n) (D : ℕ) :
    w*b*H + (2:ℝ)^D * U * (1 + Real.log c + w/c) ≤
      (64*(1+8*R*(2:ℝ)^D)*h^2/64)*n := by
  have hb : w*b*H ≤ h^2*n := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ hh (n := 2)) hn
    nlinarith only [hp, hw, mul_le_mul_of_nonneg_right ht hw, this]
  have hx : U*(1+Real.log c+w/c) ≤ 8*R*h^2*n := by
    have he : 0 ≤ R*h*n := by linarith only [hu,hU,hz]
    have hi : U ≤ 4*R*h*n := by linarith only [hu,hz,he]
    have h1 := mul_le_mul_of_nonneg_left (show 1+Real.log c+w/c ≤ 2*h by linarith) hU
    linarith only [h1,mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ 2*h)]
  linarith only [hb,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)^D)]

set_option maxHeartbeats 850000 in
theorem overlap (p : Good s d r) (hr : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      (W s m:ℝ)*(↑(W s m^2:ℕ):ℝ)*cap s r m +
        (2:ℝ)^width d * (↑(X s m+1:ℕ):ℝ) *
          (1+Real.log (T s m)+(W s m:ℝ)/T s m) ≤
      (payment s d R m/64)*N s R m := by
  filter_upwards [product p hr,sizes p.toParameters hr,eventually_ge_atTop 1] with m hp hh hm
  obtain ⟨hw,hb,_,hx⟩ := initial p.toParameters hm
  have ht : W s m ≤ T s m := by
    rw [(powers s m).2.2]; exact Nat.le_self_pow (by decide) _
  have hs : 1 ≤ s := by have := p.wide; have := p.big; omega
  have hc : T s m ≤ X s m := by
    rw [(powers s m).2.1,(powers s m).2.2]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have he : (0:ℝ) < T s m := by exact_mod_cast (show 0 < T s m by omega)
  refine join (z := X s m) (R := R) (h := 2*bits s m) (t := ↑(W s m^r:ℕ))
    (by exact_mod_cast Nat.one_le_pow r (W s m) (by omega))
    (by positivity) hp (by exact_mod_cast (show X s m+1 ≤ 2*X s m by omega))
    (by positivity) ?_ ?_ ?_ ?_ (by positivity) (width d)
  · linarith only [hh.2.1]
  · exact_mod_cast (show 1 ≤ 2*bits s m by omega)
  · apply le_trans _ (price p.toParameters hm).1
    exact add_le_add le_rfl (Real.log_le_log he (by exact_mod_cast (hc.trans (Nat.le_succ _))))
  · exact (div_le_one he).2 (by exact_mod_cast ht)

end BPSW.NumberOverlap
end

/- Adapted from BPSW.NumberRisk in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.NumberRisk

variable {D k t : ℕ}

set_option maxHeartbeats 850000 in
def divisor (D k : ℕ) := 100*D*k
set_option maxHeartbeats 850000 in
def degree (D k t : ℕ) := t/divisor D k
set_option maxHeartbeats 850000 in
def amp (D : ℕ) := 10000*D^2

set_option maxHeartbeats 850000 in
theorem bounds (hd : 0 < D) (hk : 0 < k) (ht : 16 ≤ t) :
    (↑(degree D k t):ℝ)+1 ≤ (t:ℝ)/8 ∧
    (t:ℝ) ≤ ((degree D k t:ℝ)+1)*(100*D*k:ℝ) := by
  have hp : 100 ≤ divisor D k :=
    (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ hk)
  have hlo : degree D k t * 100 ≤ t := (Nat.mul_le_mul_left _ hp).trans
    (Nat.div_mul_le_self t _)
  have hhi : t ≤ (degree D k t+1)*divisor D k := by
    have := Nat.mod_lt t (by omega : 0 < divisor D k)
    have := Nat.div_add_mod t (divisor D k)
    unfold degree
    nlinarith
  rw [le_div_iff₀ (by norm_num)]
  exact ⟨by exact_mod_cast (show (degree D k t+1)*8 ≤ t by omega),
    by unfold divisor at hhi; exact_mod_cast hhi⟩

set_option maxHeartbeats 850000 in
private theorem algebra {a h T H D b : ℝ} (ha : 0 < a) (ht : 0 ≤ T) (hd : 0 ≤ D)
    (hs : 10*(D+1)*a ≤ D*T) (hh : 10*H*h^4 ≤ a) (hb : 100*D*T ≤ b*a) :
    10*((D+1)*T + T^2*(D/a + D*(h^2/a)^2*H)) ≤ T/8*b := by
  have h1 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ T*a)
  have h2 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ D*T^2)
  have h3 := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ T*a)
  field_simp
  linarith only [h1,h2,h3,mul_nonneg (mul_nonneg hd ha.le) (sq_nonneg T)]

set_option maxHeartbeats 850000 in
theorem risk {h H : ℝ} (hd : 0 < D) (hk : 0 < k) (ht : 16 ≤ t)
    (hs : 10*(D+1)*(amp D*k) ≤ t) (hh : 10*H*h^4 ≤ (↑(amp D*k:ℕ):ℝ)) :
    10*PoolRates.charge (amp D*k:ℕ) h t H D ≤
      ((t:ℝ)/8)*((degree D k t:ℝ)+1) := by
  refine algebra (by unfold amp; positivity) (by positivity) (by positivity) ?_ hh ?_
  · exact_mod_cast hs.trans (Nat.le_mul_of_pos_left _ hd)
  have he := mul_le_mul_of_nonneg_left (bounds hd hk ht).2
    (by positivity : 0 ≤ 100*(D:ℝ))
  unfold amp
  push_cast
  linarith only [he]

set_option maxHeartbeats 850000 in
theorem pair {C : ℝ} {M : ℕ} (hm : 200*(2*C+2*D+1)*(amp D:ℝ)^2 ≤ M) (k : ℕ) :
    100*((2*C+2*D+1)*(↑(amp D*k:ℕ):ℝ)^2) ≤ Real.log (↑(2^(M*k^2):ℕ):ℝ) := by
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have hl := mul_le_mul_of_nonneg_left SieveDyadic.log_bounds.1
    (by positivity : 0 ≤ (M:ℝ)*k^2)
  linarith only [hl,mul_le_mul_of_nonneg_right hm (sq_nonneg (k:ℝ))]

end BPSW.NumberRisk
end

/- Adapted from BPSW.NumberSample in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor

namespace BPSW.NumberSample

open BPSW.NumberOverlap BPSW.NumberRisk

variable {s d r m F R : ℕ}

set_option maxHeartbeats 850000 in
def size (s F m : ℕ) := F*(bits s m+1)^7*W s m^800

set_option maxHeartbeats 850000 in
theorem growth (p : Parameters s d) (hf : 0 < F) (R : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      W s m^800 ≤ size s F m ∧ size s F m ≤ W s m^801 ∧
      10*(width d+1)*amp (width d) ≤ W s m ∧
      10*payment s d R m*(2*bits s m:ℝ)^4 ≤ W s m ∧
      (2*bits s m:ℝ)^2 ≤ W s m := by
  filter_upwards [NumberFloor.growth p (F*128) 7,
    NumberFloor.growth p (↑(10*(width d+1)*amp (width d):ℕ):ℝ) 0,
    NumberFloor.growth p (640*factor d R) 6,
    NumberFloor.growth p 4 2,eventually_ge_atTop 1] with m ha hb hc he hm
  have hh := (initial p hm).2.1
  have ht : F*(bits s m+1)^7 ≤ W s m := by
    refine (Nat.mul_le_mul_left F (Nat.pow_le_pow_left
      (show bits s m+1 ≤ 2*bits s m by omega) 7)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact_mod_cast ha
  rw [pow_zero,mul_one] at hb
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),?_,by exact_mod_cast hb,?_,?_⟩
  · rw [size,pow_succ' _ 800]
    exact Nat.mul_le_mul_right _ ht
  · unfold payment
    linarith only [hc]
  · linarith only [he]

set_option maxHeartbeats 850000 in
theorem compares {w k D : ℕ} (hw : 2 ≤ w) (hd : 0 < D) (hr : 1000 ≤ r)
    (hlo : w^800 ≤ k) (hhi : k ≤ w^801) (hD : 10*(D+1)*amp D ≤ w) :
    w ≤ amp D*k ∧ amp D*k ≤ w^802 ∧ 10*(D+1)*(amp D*k) ≤ w^r ∧
    16 ≤ w^r := by
  have ha : 0 < amp D := by unfold amp; positivity
  have hh : amp D ≤ w := (Nat.le_mul_of_pos_left _ (by positivity)).trans hD
  have he : 0 < w := by omega
  refine ⟨((Nat.le_self_pow (by decide : 800 ≠ 0) w).trans hlo).trans
    (Nat.le_mul_of_pos_left _ ha),?_,?_,?_⟩
  · rw [pow_succ' w 801]
    exact Nat.mul_le_mul hh hhi
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul hD hhi).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right he (by omega))
  exact (Nat.pow_le_pow_left hw 4).trans (Nat.pow_le_pow_right he (by omega))

set_option maxHeartbeats 850000 in
set_option maxRecDepth 20000 in
theorem small (p : Good s d r) (hr : 1000 ≤ r) (hm : 0 < m)
    {a H : ℝ} (ha : 0 < a) (hu : a ≤ (W s m:ℝ)^802)
    (he : 10*H*(2*bits s m:ℝ)^4 ≤ W s m) (hg : 0 < H) :
    2*(a*(2*H+1)) ≤ (Z s d m:ℝ)^(11/100:ℝ) ∧
    a/(2*bits s m:ℝ)^2 ≤ Z s d m := by
  obtain ⟨hw,hb,_,_⟩ := initial p.toParameters hm
  have h0 : (100:ℝ) ≤ bits s m := by exact_mod_cast hb
  have ht : (1:ℝ) < W s m := by exact_mod_cast hw
  have hd := p.big
  have hs : 10000*d ≤ 8*s := by
    have := p.margin
    nlinarith
  have hx : W s m^10000 ≤ Z s d m := by
    rw [W,← pow_mul,Z]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.le_div_iff_mul_le (by omega),(powers s m).1]
    linarith only [Nat.mul_le_mul_left (step s m) hs]
  have hw' : 2*(2*H+1) ≤ (W s m:ℝ)^2 := by
    have hh := one_le_pow₀ (show (1:ℝ) ≤ 2*bits s m by linarith) (n := 4)
    have h2 : (2:ℝ) ≤ W s m := by exact_mod_cast hw
    nlinarith only [mul_le_mul_of_nonneg_left hh hg.le,he,h2,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (W s m))]
  have hx' : (W s m:ℝ)^10000 ≤ Z s d m := by exact_mod_cast hx
  constructor
  · calc
      _ = a*(2*(2*H+1)) := by ring
      _ ≤ (W s m:ℝ)^802 * (W s m:ℝ)^2 := mul_le_mul hu hw' (by positivity) (by positivity)
      _ ≤ (W s m:ℝ)^1100 := by
        rw [← pow_add]; exact pow_le_pow_right₀ ht.le (by decide)
      _ = ((W s m:ℝ)^10000)^(11/100:ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx' (by norm_num)
  exact (div_le_self ha.le (one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*bits s m))).trans
    (hu.trans ((pow_le_pow_right₀ ht.le (by decide : 802 ≤ 10000)).trans hx'))

end BPSW.NumberSample
end

/- Adapted from BPSW.NumberPop in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.NumberPop

set_option maxHeartbeats 650000 in
private theorem room_power {s d m : ℕ} (p : Parameters s d) (hm : 0 < m) :
    (W s m^2 * B s m)^100 ≤ X s m^6 := by
  have hw := (initial p hm).1
  have hs := (widths p hm).1
  have hB : B s m^20 = X s m := by
    rw [B, ← pow_mul, (lengths p m).2.2.2.2.1, X]
  have hW : W s m^200 ≤ X s m := by
    rw [(powers s m).2.1]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ = W s m^200 * (B s m^20)^5 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ X s m * (X s m)^5 := by rw [hB]; exact Nat.mul_le_mul_right _ hW
    _ = _ := (pow_succ' _ 5).symm

set_option maxHeartbeats 650000 in
theorem room {s d m : ℕ} (p : Parameters s d) (hm : 0 < m) :
    W s m^2 * B s m ≤ X s m := by
  have hx : 0 < X s m := by unfold X; positivity
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (100 : ℕ) ≠ 0)).mp
  exact (room_power p hm).trans (Nat.pow_le_pow_right hx (by decide))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 20000 in

theorem pop {s d R : ℕ} (p : Parameters s d) (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      93 * Real.log (↑(X s m+1 : ℕ) : ℝ) ≤
        100 * Real.log ((N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8) := by
  filter_upwards [NumberFloor.sizes p hR, NumberFloor.growth p (64*R) 1,
    eventually_ge_atTop 1] with m hsize hg hm
  obtain ⟨hn, hsize, _⟩ := hsize
  obtain ⟨hw, hell, _, hWX⟩ := initial p hm
  have hW₀ : (0 : ℝ) < W s m := Nat.cast_pos.mpr (by omega)
  have hN₀ : (0 : ℝ) < N s R m := Nat.cast_pos.mpr hn
  have hB₀ : (0 : ℝ) < B s m := by unfold B; positivity
  have hx₀ : (0 : ℝ) < X s m := by unfold X; positivity
  have hx₁ : (1 : ℝ) ≤ X s m := by exact_mod_cast hw.le.trans hWX
  have hmul : 8 * (X s m : ℝ) ≤ (W s m : ℝ) * N s R m := by
    have h16 : 16*(R : ℝ)*bits s m ≤ W s m := by
      rw [pow_one] at hg
      have ht : 0 ≤ (R : ℝ)*bits s m := by positivity
      linarith only [hg, ht]
    calc
      _ ≤ 8 * (2*(R : ℝ)*bits s m*N s R m) :=
        mul_le_mul_of_nonneg_left hsize (by norm_num)
      _ = (16*(R : ℝ)*bits s m)*N s R m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h16 hN₀.le
  let base : ℝ := (W s m : ℝ)^2 * B s m
  have hb₀ : 0 < base := by dsimp [base]; positivity
  have hcompare : (X s m : ℝ)/base ≤ (N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8 := by
    rw [show (N s R m : ℝ)*(1/((W s m : ℝ)*B s m))/8 =
        (N s R m : ℝ)/(8*(W s m : ℝ)*B s m) by ring]
    apply (div_le_div_iff₀ hb₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hmul
      (show 0 ≤ (W s m : ℝ)*B s m by positivity)
    dsimp [base]
    convert h using 1 <;> ring
  have hpow : base^100 ≤ (X s m : ℝ)^6 := by
    dsimp [base]
    exact_mod_cast room_power p hm
  have hbase := Real.log_le_log (pow_pos hb₀ _) hpow
  rw [Real.log_pow, Real.log_pow] at hbase
  have hhigh := Real.log_le_log (div_pos hx₀ hb₀) hcompare
  rw [Real.log_div hx₀.ne' hb₀.ne'] at hhigh
  have hx93 : (2 : ℝ)^93 ≤ X s m := by
    exact_mod_cast (show (2 : ℕ)^93 ≤ X s m by
      unfold X
      exact Nat.pow_le_pow_right (by decide) (by omega))
  have hlower := Real.log_le_log (show (0 : ℝ) < 2^93 by positivity) hx93
  rw [Real.log_pow] at hlower
  have hxplus : (↑(X s m+1 : ℕ) : ℝ) ≤ 2*(X s m : ℝ) := by
    push_cast
    linarith
  have hupper := Real.log_le_log (show (0 : ℝ) < (↑(X s m+1 : ℕ) : ℝ) by positivity) hxplus
  rw [Real.log_mul (by norm_num) hx₀.ne'] at hupper
  norm_num only [Nat.cast_ofNat] at hbase hlower
  linarith only [hbase, hhigh, hlower, hupper]

end BPSW.NumberPop
end

/- Adapted from BPSW.NumberEnergy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open Filter BPSW.BoxDyadic BPSW.NumberBase

namespace BPSW.NumberEnergy

set_option maxHeartbeats 650000 in
noncomputable def C (s d R : ℕ) : ℝ :=
  16 * (2 + (4*(R : ℝ)*P s)^2 * (24*(G d)^2+24) * Real.exp 16)

set_option maxHeartbeats 650000 in
theorem positive (s d R : ℕ) : 0 < C s d R := by
  unfold C
  positivity

set_option maxHeartbeats 650000 in
theorem energy {s d R : ℕ} (p : Parameters s d) (hR : 0 < R) :
    ∀ᶠ m : ℕ in atTop,
      PrimePair.upper (X s m+1) (width d) (Z s d m) (W s m) (bits s m) (N s R m)
        (1/((W s m : ℝ)*B s m)) ((W s m : ℝ)/T s m) (W s m) ≤
          (C s d R /16)*(N s R m : ℝ)^2 := by
  filter_upwards [NumberFloor.sizes p hR,
    NumberFloor.growth p (8*(R : ℝ)*(width d : ℝ)^2) 2, NumberFloor.growth p 4 2,
    eventually_ge_atTop 1] with m hsize hg h4 hm
  obtain ⟨hn, hsize, _⟩ := hsize
  obtain ⟨hw, hell, _, hWX⟩ := initial p hm
  obtain ⟨hlog, hfee, hzband⟩ := NumberFloor.price p hm
  let x : ℝ := X s m
  let x' : ℝ := ↑(X s m+1 : ℕ)
  let w : ℝ := W s m
  let b : ℝ := B s m
  let t : ℝ := T s m
  let l : ℝ := bits s m
  let n : ℝ := N s R m
  let D : ℝ := width d
  let f : ℝ := PrimeCharge.fee (X s m+1) (W s m)
  let g : ℝ := l * (7056 / Real.log (Z s d m))
  have hl : 0 < l := Nat.cast_pos.mpr (by omega)
  have hw₀ : 0 < w := Nat.cast_pos.mpr (by omega)
  have hb₀ : 0 < b := by dsimp [b, B]; positivity
  have ht₀ : 0 < t := by dsimp [t, T]; positivity
  have hn₀ : 0 ≤ n := (Nat.cast_pos.mpr hn : (0 : ℝ) < N s R m).le
  have hx₀ : 0 ≤ x := Nat.cast_nonneg _
  have hx'₀ : 0 ≤ x' := Nat.cast_nonneg _
  have hR₀ : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hP₀ : 0 ≤ P s := by unfold P; positivity
  have hX : x' ≤ 2*x := by
    have hh : (1 : ℝ) ≤ (X s m : ℝ) := by exact_mod_cast hw.le.trans hWX
    dsimp [x', x]
    push_cast
    linarith
  have hlog' : Real.log x' ≤ 2*l := by
    change 1 + Real.log x' ≤ 2*l at hlog
    linarith
  have hg' : 8*(R : ℝ)*D^2*l^2 ≤ w := hg
  have hwt : w^2 ≤ t := by
    have hNat : W s m^2 ≤ T s m := by
      rw [(powers s m).2.2]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    dsimp [w, t]
    exact_mod_cast hNat
  have hroom : w^2*b ≤ x := by
    dsimp [w, b, x]
    exact_mod_cast NumberPop.room p hm
  have hscale : 0 < 2*(R : ℝ)*l := mul_pos (mul_pos (by norm_num) hR₀) hl
  have hsize' : x ≤ (2*(R : ℝ)*l)*n := hsize
  have ha : D^2 * Real.log x' / (1/(w*b)) ≤ n := by
    apply le_of_mul_le_mul_left _ hscale
    rw [div_div_eq_mul_div, div_one]
    calc
      _ ≤ (2*(R : ℝ)*l) * ((D^2*(2*l))*(w*b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog' (sq_nonneg _)) (mul_nonneg hw₀.le hb₀.le)) hscale.le
      _ = (4*(R : ℝ)*D^2*l^2)*(w*b) := by ring
      _ ≤ w*(w*b) := mul_le_mul_of_nonneg_right
        (le_trans (by linarith only [show 0 ≤ (R : ℝ)*D^2*l^2 by positivity]) hg')
        (mul_nonneg hw₀.le hb₀.le)
      _ = w^2*b := by ring
      _ ≤ x := hroom
      _ ≤ _ := hsize'
  have hc : x'*(D^2 * Real.log x')*(w/t) ≤ n := by
    have hratio : ((8*(R : ℝ)*D^2*l^2)*w)/t ≤ 1 := by
      apply (div_le_iff₀ ht₀).mpr
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right hg' hw₀.le).trans (by simpa only [pow_two] using hwt)
    apply le_of_mul_le_mul_left _ hscale
    calc
      _ ≤ (2*(R : ℝ)*l) * ((2*x)*(D^2*(2*l))*(w/t)) := by
        apply mul_le_mul_of_nonneg_left _ hscale.le
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hw₀.le ht₀.le)
        calc
          _ ≤ x'*(D^2*(2*l)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog' (sq_nonneg _)) hx'₀
          _ ≤ _ := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = x * (((8*(R : ℝ)*D^2*l^2)*w)/t) := by ring
      _ ≤ x := mul_le_of_le_one_right hx₀ hratio
      _ ≤ _ := hsize'
  have hf₀ : 0 ≤ f := by
    have h := Real.log_pos (by exact_mod_cast hw : (1 : ℝ) < W s m)
    dsimp [f, PrimeCharge.fee]
    exact div_nonneg (by positivity) h.le
  have hf : f ≤ 2*(R : ℝ)*P s*n := by
    calc
      _ ≤ P s*x/l := hfee
      _ ≤ P s*((2*(R : ℝ)*l)*n)/l :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsize' hP₀) hl.le
      _ = _ := by
        field_simp [hl.ne']
  have hg₀ : 0 ≤ g := by
    have hZ : 1 < Z s d m := by
      have hh := (NumberBase.compare p hm).1
      have hW : W s m ≤ W s m^2 := Nat.le_self_pow (by decide) _
      omega
    have h := Real.log_pos (by exact_mod_cast hZ : (1 : ℝ) < Z s d m)
    dsimp [g]
    exact mul_nonneg hl.le (div_nonneg (by norm_num) h.le)
  have hgb : g ≤ G d := by
    change 1+g ≤ G d at hzband
    linarith
  have hlog₀ : 0 ≤ 1 + Real.log x' := by
    have hx'₁ : 1 ≤ x' := by
      dsimp [x']
      exact_mod_cast (show 1 ≤ X s m+1 by omega)
    linarith [Real.log_nonneg hx'₁]
  have hlogSq : (1+Real.log x')^2/w ≤ 1 := by
    change 1 + Real.log x' ≤ 2*l at hlog
    have hh := pow_le_pow_left₀ hlog₀ hlog 2
    exact (div_le_iff₀ hw₀).mpr (by
      rw [one_mul]
      change 4*l^2 ≤ w at h4
      linarith only [hh, h4])
  have hbracket : 24*g^2 + 24*(1 + Real.log x')^2/w ≤ 24*(G d)^2 + 24 := by
    have hh := pow_le_pow_left₀ hg₀ hgb 2
    rw [mul_div_assoc]
    linarith only [hh, hlogSq]
  have hfSq : (2*f)^2 ≤ (4*(R : ℝ)*P s*n)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) hf₀)
    linarith only [hf]
  change n * (D^2 * Real.log x' / (1/(w*b)) + x'*(D^2 * Real.log x')*(w/t)) +
        ((2*f)^2 * (24*g^2 + 24*(1 + Real.log x')^2/w)) * Real.exp 16 ≤ _
  calc
    _ ≤ n*(n+n) + ((4*(R : ℝ)*P s*n)^2 * (24*(G d)^2+24)) * Real.exp 16 := by
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha hc) hn₀) ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hfSq hbracket (by positivity) (sq_nonneg _)
    _ = _ := by
      change _ = (C s d R / 16) * n^2
      unfold C
      ring

end BPSW.NumberEnergy
end

/- Adapted from BPSW.NumberScalars in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor

namespace BPSW.NumberScalars

open BPSW.NumberOverlap BPSW.NumberRisk BPSW.NumberSample BPSW.NumberOuter

variable {s d r m F R M : ℕ}

set_option maxHeartbeats 850000 in
def amount (d : ℕ) := 4*amp (width d)*(width d+1)

set_option maxHeartbeats 850000 in
def Constant (s d R M : ℕ) : Prop :=
  0 < M ∧ 200*(2*NumberEnergy.C s d R+2*width d+1)*(amp (width d):ℝ)^2 ≤ M

set_option maxHeartbeats 850000 in
theorem exists_constant (s d R : ℕ) : ∃ M : ℕ, Constant s d R M := by
  obtain ⟨M,h⟩ := exists_nat_gt
    (200*(2*NumberEnergy.C s d R+2*width d+1)*(amp (width d):ℝ)^2)
  have := NumberEnergy.positive s d R
  exact ⟨M,Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) h),h.le⟩

set_option maxHeartbeats 850000 in
structure Shape (F R M b l q : ℕ) (u : Numbers s d r m) : Prop where
  pool : u.N = N s R m
  D : u.D = width d
  a : u.a = (↑(amp (width d)*size s F m:ℕ):ℝ)
  h : u.h = 2*bits s m
  target : u.target = (↑(W s m^r:ℕ):ℝ)
  K : u.K = amount d*size s F m
  degree_eq : u.degree = degree (width d) (size s F m) (W s m^r)
  mix : u.s = b
  freq : u.m = l
  top : u.qmax = q
  V : u.V = 2^(M*(size s F m)^2)
  G : u.G = payment s d R m
  t : u.t = W s m^r
  J : u.J = s
  j : u.j = bits s m
  Y : u.Y = W s m

set_option maxHeartbeats 850000 in
theorem build (p : Good s d r) (hr : 1000 ≤ r) (hf : 0 < F) (hR : 0 < R)
    (hM : Constant s d R M) : ∀ᶠ m : ℕ in atTop,
      ∀ b l q : ℕ, ∃ u : Numbers s d r m, Shape F R M b l q u := by
  have hp := p.toParameters
  filter_upwards [NumberFloor.sizes hp hR, NumberSample.growth hp hf R,
    NumberPop.pop hp hR, product p hR, NumberEnergy.energy hp hR, overlap p hR,
    eventually_ge_atTop 1] with m hn hc hpop hprod he ho hm
  obtain ⟨hw,hb,_,_⟩ := initial hp hm
  obtain ⟨hz,hzx,hzD,hj,hJ⟩ := NumberBase.compare hp hm
  obtain ⟨hh,hx,_,_,hspace,_⟩ := gap p hm
  have hd : 0 < width d := by unfold width; omega
  obtain ⟨hlo,hhi,hD,hpay,hfe⟩ := hc
  obtain ⟨ha,hau,hs,ht⟩ := compares hw hd hr hlo hhi hD
  have hk : 0 < size s F m := lt_of_lt_of_le (by positivity) hlo
  have ha' : (0:ℝ) < (↑(amp (width d)*size s F m:ℕ):ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hg : 0 < payment s d R m := by unfold payment factor; positivity
  obtain ⟨hsm,hfl⟩ := small p hr hm ha' (by exact_mod_cast hau) hpay hg
  have ht' : 0 < T s m := by unfold T; positivity
  have hM' := hM.1
  intro b l q
  refine ⟨{
    N := N s R m
    D := width d
    a := (↑(amp (width d)*size s F m:ℕ):ℝ)
    h := 2*bits s m
    target := (↑(W s m^r:ℕ):ℝ)
    K := amount d*size s F m
    degree := degree (width d) (size s F m) (W s m^r)
    s := b
    m := l
    qmax := q
    C := NumberEnergy.C s d R
    V := 2^(M*(size s F m)^2)
    G := payment s d R m
    t := W s m^r
    J := s
    j := bits s m
    L := T s m
    Q := W s m
    Y := W s m
    hN := hn.1
    hA := by unfold B; positivity
    hB := one_lt_pow₀ hw (by decide)
    hH := hh
    hW := by omega
    ha := ha'
    hh := (price hp hm).1
    hG := hg
    hT := by positivity
    hX := hx.trans (Nat.le_succ _)
    hzX := (Nat.le_mul_of_pos_left _ (by omega)).trans (hzx.trans (Nat.le_succ _))
    hD := lt_trans (by omega) hzD
    hJ := hJ
    hj := hj
    hL := ht'
    hLT := le_rfl
    hQ := by omega
    hZ := hz
    hY := by exact_mod_cast hw
    space := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hspace.trans (Nat.le_succ _))
    pop := hpop
    small := hsm
    floor := hfl
    product := hprod
    hC := NumberEnergy.positive _ _ _
    ht := by positivity
    fixed := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16) (Nat.cast_nonneg _))
      (by positivity)).trans hprod
    energy := he
    overlap := ho
    large_fee := hfe.trans (Nat.cast_le.mpr ha)
    degree_bound := (bounds hd hk ht).1
    pos := one_lt_pow₀ (by decide) (by positivity)
    pair := pair hM.2 _
    count := by
      unfold amount
      push_cast
      linarith
    risk := risk hd hk ht hs (hpay.trans (Nat.cast_le.mpr ha))
  },by constructor <;> rfl⟩

end BPSW.NumberScalars
end

/- Adapted from BPSW.NumberTests in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor

namespace BPSW.NumberTests

open BPSW.NumberScalars BPSW.NumberOuter BPSW.CutoffMenu

variable {s d r : ℕ}

set_option maxHeartbeats 850000 in
def Compatible (s d r : ℕ) : Prop :=
  ∃ A : ℕ, 2 ≤ A ∧ ∀ R M : ℕ, 0 < R → 0 < M →
    ∃ F t : ℕ, 0 < F ∧ ∀ J : ℕ, ∀ u : Menu J, (∀ i, t ≤ u.n i) →
      ∃ j : ℕ, ∀ᶠ m : ℕ in atTop, ∃ v b l q : ℕ, m ≤ v ∧
        ∀ x : Numbers s d r m, Shape F R M b l q x →
          ∀ i : Fin J, Nonempty (CleanPackage.Test x u A (W s m) v j i)

set_option maxHeartbeats 850000 in
def Budget : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ r : ℕ, 1000 ≤ r ∧
    ∃ᶠ s : ℕ in atTop, Good s d r ∧ Compatible s d r

set_option maxHeartbeats 850000 in
theorem task (p : Good s d r) (hr : 1000 ≤ r) (hc : Compatible s d r) :
    Task s d r := by
  obtain ⟨A,hA,h⟩ := hc
  refine ⟨A,hA,?_⟩
  intro R hR
  obtain ⟨M,hM⟩ := exists_constant s d R
  obtain ⟨F,t,hf,hu⟩ := h R M hR hM.1
  refine ⟨t,?_⟩
  intro J u ht
  obtain ⟨j,hj⟩ := hu J u ht
  refine ⟨j,?_⟩
  filter_upwards [hj,build p hr hf hR hM] with m he hb
  obtain ⟨v,b,l,q,hv,hq⟩ := he
  obtain ⟨x,hx⟩ := hb b l q
  exact ⟨v,hv,⟨⟨x,hx.D,hx.pool,hx.j,hx.Y,hq x hx⟩⟩⟩

set_option maxHeartbeats 850000 in
theorem numerical (h : Budget) : BoxClosure.Numerical := by
  apply Filter.Eventually.frequently
  filter_upwards [h] with d hd
  obtain ⟨r,hr,hs⟩ := hd
  refine ⟨r+4,?_⟩
  exact hs.mono fun s hx =>
    ⟨hx.1.toParameters,fun δ hδ => NumberOuter.sizes hx.1 (task hx.1 hr hx.2) δ hδ⟩

set_option maxHeartbeats 850000 in
theorem not_correct_ss (h : BoxClosure.PrimeMass) (hn : Budget) :
    ¬ BPSW.NegFifteenFullNeighbours.SelfridgeStatement :=
  BoxClosure.not_correct_ss h (numerical hn)

end BPSW.NumberTests
end

/- Adapted from BPSW.JointBase in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointBase

set_option maxHeartbeats 850000 in
structure Base (s d r : ℕ) extends Good s d r where
  c : ℕ
  U : ℕ
  H : ℕ
  P : ℕ
  A : ℕ
  B : ℕ
  C : ℕ
  order_eq : C = amount d
  hC : 0 < C
  hc : 0 < c
  hcD : 100000000*d*width d ≤ c
  hU : 6400000*(C+1) ≤ U
  hH : H = 4*C*U
  hP : 1000 ≤ P
  hP' : 10000*c*H ≤ P
  hU' : U+804 ≤ 64*P
  hA : 0 < A
  hB : 0 < B
  high : 384*4410000*H*A ≤ 8*s
  slots : P*A = 500*c*s
  master : 36*s ≤ B*U*A
  upper : 1000*P ≤ 8*s
  large : 7000*P ≤ r

variable {s d r : ℕ}

set_option maxHeartbeats 850000 in
theorem enough (h : ∀ s d r : ℕ, Base s d r → NumberTests.Compatible s d r) :
    NumberTests.Budget := by
  filter_upwards [eventually_ge_atTop 100000] with d hd
  let C := amount d
  let c := 100000000*d*width d
  let U := 100000000*(C+1)
  let H := 4*C*U
  let P := 1000000000*4410000*c*H
  let B := 10000000000*4410000*C
  let r := 256000*P+800
  have hd' : 0 < d := by omega
  have hD : 0 < width d := by unfold width; omega
  have hC : 0 < C := by unfold C amount NumberRisk.amp; positivity
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 < U := by unfold U; positivity
  have hh : 0 < H := by unfold H; positivity
  have he : 1000 ≤ P := by
    have := Nat.mul_pos hc hh
    unfold P
    linarith
  refine ⟨r,by unfold r; omega,frequently_atTop.mpr ?_⟩
  intro n
  let S := 40000*d*(2*d*(r+10)+n+1)
  let s := P*S
  let A := 500*c*S
  have hS : 2*d*(r+10)+n+1 ≤ S :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hs : S ≤ s := Nat.le_mul_of_pos_left _ (by omega)
  have hmargin : 2*d*(r+10) ≤ s :=
    (Nat.le_add_right _ n).trans ((Nat.le_succ _).trans (hS.trans hs))
  have hp : Good s d r := by
    have hl : 2*d ≤ 2*d*(r+10) := Nat.le_mul_of_pos_right _ (by omega)
    exact ⟨⟨hd,hl.trans hmargin,dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _⟩,by unfold r; omega,hmargin⟩
  refine ⟨s,(Nat.le_add_left _ _).trans ((Nat.le_succ _).trans (hS.trans hs)),hp,h s d r ⟨hp,c,U,H,P,A,B,C,rfl,hC,hc,le_rfl,?_,rfl,he,
    ?_,?_,by unfold A; positivity,by unfold B; positivity,?_,?_,?_,?_,?_⟩⟩
  · unfold U; omega
  · unfold P
    linarith only [Nat.zero_le (c*H)]
  · have hl : U ≤ c*C*U := Nat.le_mul_of_pos_left _ (by positivity)
    have hm : 1 ≤ U := hu
    unfold P H
    linarith only [hl,hm]
  · unfold A s P
    linarith only [Nat.zero_le (c*H*S)]
  · unfold A s; ring
  · unfold s P H B A
    linarith only [Nat.zero_le (c*C*U*S)]
  · unfold s
    have h' : 1000 ≤ 8*S := by
      have := Nat.le_mul_of_pos_right (2*d) (by omega : 0 < r+10)
      omega
    linarith only [Nat.mul_le_mul_left P h']
  · unfold r; omega

end BPSW.JointBase
end

/- Adapted from BPSW.JointGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointGrid

open BPSW.JointBase
variable {s d r m : ℕ} (o : Base s d r)

set_option maxHeartbeats 850000 in
def mulR := (64*4410000)*(20000000*o.c)*50*(24*s)
set_option maxHeartbeats 850000 in
def F := o.A*mulR o^8
set_option maxHeartbeats 850000 in
def amb := o.C*o.A
set_option maxHeartbeats 850000 in
def v (m : ℕ) := mulR o*(bits s m+1)*W s m^100
set_option maxHeartbeats 850000 in
def k (m : ℕ) := NumberSample.size s (F o) m
set_option maxHeartbeats 850000 in
def rho (m : ℕ) := (v o m)^8/(64*4410000)
set_option maxHeartbeats 850000 in
def E (m : ℕ) := k o m/(20000000*o.c)
set_option maxHeartbeats 850000 in
def order (m : ℕ) := 20000*E o m
set_option maxHeartbeats 850000 in
def freq (m : ℕ) := 1000*order o m-1
set_option maxHeartbeats 850000 in
def slope (m : ℕ) := o.H*k o m/(24*s)
set_option maxHeartbeats 850000 in
def Pbit (m : ℕ) := o.P * step s m
set_option maxHeartbeats 850000 in
def Hbit (m : ℕ) := o.H * step s m
set_option maxHeartbeats 850000 in
def Ubit (m : ℕ) := o.U * step s m
set_option maxHeartbeats 850000 in
def win (m : ℕ) := (8+2*amb o)*v o m^8
set_option maxHeartbeats 850000 in
def tower (m : ℕ) := (bits s m+1)^(24*s)
set_option maxHeartbeats 850000 in
def idx (m : ℕ) := 16*s*((o.C*k o m+1)*(4000*o.B*tower (s := s) m))

set_option maxHeartbeats 850000 in
theorem positive : 0 < mulR o ∧ 0 < F o ∧ 0 < o.H ∧ 0 < o.U := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  have hc := o.hc
  have ha := o.hA
  have hu : 0 < o.U := by have := o.hU; omega
  have := o.hC
  rw [o.hH]
  unfold F mulR
  exact ⟨by positivity,by positivity,by positivity,hu⟩

set_option maxHeartbeats 850000 in
theorem exacts (m : ℕ) :
    v o m^8 = 64*4410000*rho o m ∧ k o m = 20000000*o.c*E o m ∧
    24*s*slope o m = o.H*k o m := by
  have hd : mulR o ∣ k o m := by
    unfold k NumberSample.size F
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _) _
  have hv : 64*4410000 ∣ v o m := by
    unfold v mulR
    repeat' first | exact dvd_rfl | apply dvd_mul_of_dvd_left
  have he : 20000000*o.c ∣ mulR o := by
    unfold mulR
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hs : 24*s ∣ mulR o := dvd_mul_left _ _
  exact ⟨(Nat.mul_div_cancel' (hv.trans (dvd_pow_self _ (by decide)))).symm,
    (Nat.mul_div_cancel' (he.trans hd)).symm,
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (hs.trans hd) _)⟩

set_option maxHeartbeats 850000 in
theorem lengths (m : ℕ) :
    k o m*(bits s m+1) = o.A*v o m^8 ∧
    k o m = o.A*mulR o*W s m^100*v o m^7 ∧
    o.C*k o m*(bits s m+1) = amb o*v o m^8 := by
  unfold k NumberSample.size F v amb
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 850000 in
theorem weights (hm : 0 < m) :
    0 < k o m ∧ 0 < E o m ∧ 0 < rho o m ∧
    k o m = o.c*(freq o m+1) ∧ freq o m = 2*(500*order o m-1)+1 ∧
    10000000*(E o m+1) ≤ freq o m+1 := by
  obtain ⟨hr,hf,_,_⟩ := positive o
  have hw := (initial o.toParameters hm).1
  have hv : 0 < v o m := by unfold v; positivity
  have hk : 0 < k o m := by unfold k NumberSample.size; positivity
  obtain ⟨hv',hk',_⟩ := exacts o m
  have he := Nat.pos_of_mul_pos_left (hk.trans_eq hk')
  have hp := Nat.pos_of_mul_pos_left ((pow_pos hv 8).trans_eq hv')
  refine ⟨hk,he,hp,?_,?_,?_⟩
  · rw [freq,order,Nat.sub_add_cancel (by omega)]
    linarith only [hk']
  · unfold freq order; omega
  · unfold freq order; omega

end BPSW.JointGrid
end

/- Adapted from BPSW.JointHeight in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointHeight

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
include o

set_option maxHeartbeats 850000 in
theorem bounds (hm : 0 < m) :
    0 < step s m ∧ bits s m + 1 ≤ 9*s*step s m ∧
    1000*Pbit o m ≤ bits s m ∧ 0 < Pbit o m ∧
    10000*o.c*Hbit o m ≤ Pbit o m ∧ 7000*Pbit o m ≤ step s m*r := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  have hw : 0 < step s m := by unfold step; positivity
  have hp := o.hP
  rw [(powers s m).1,Pbit,Hbit]
  exact ⟨hw,by linarith only [Nat.mul_pos hs hw],
    by linarith only [Nat.mul_le_mul_right (step s m) o.upper],by positivity,
    by linarith only [Nat.mul_le_mul_right (step s m) o.hP'],
    by linarith only [Nat.mul_le_mul_right (step s m) o.large]⟩

set_option maxHeartbeats 850000 in
theorem high (m : ℕ) : 6*(Hbit o m*k o m) ≤ rho o m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*4410000*(bits s m+1) by positivity)
  have he := Nat.mul_le_mul_right (step s m*v o m^8) o.high
  have hw := congrArg (fun q => o.H*step s m*q) (JointGrid.lengths o m).1
  have hh := congrArg (fun q => q*(bits s m+1)) (exacts o m).1
  have hb := congrArg (fun q => q*v o m^8) (powers s m).1
  unfold Hbit
  linarith only [he,hw,hh,hb,Nat.zero_le (v o m^8)]

set_option maxHeartbeats 850000 in
theorem master (hm : 0 < m) (hv : 4 ≤ v o m) :
    2*SieveDyadic.bits (v o m) ≤ Ubit o m*o.B*k o m := by
  have he : 2*SieveDyadic.bits (v o m) ≤ 3*v o m^8 := by
    rw [SieveDyadic.bits,pow_succ _ 7]
    linarith only [Nat.mul_le_mul_left (v o m^7) hv]
  refine he.trans ?_
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (bits s m))
  have hl := Nat.mul_le_mul_right (step s m*v o m^8) o.master
  have ht := Nat.mul_le_mul_right (v o m^8) (bounds o hm).2.1
  have hw := congrArg (fun q => o.U*step s m*o.B*q) (JointGrid.lengths o m).1
  unfold Ubit
  linarith only [hl,ht,hw,Nat.zero_le (s*step s m*v o m^8)]

set_option maxHeartbeats 850000 in
theorem top (hm : 0 < m) (hv : 4 ≤ v o m) :
    16*SieveDyadic.bits (v o m) ≤ Pbit o m*freq o m := by
  have he : 16*SieveDyadic.bits (v o m) ≤ 24*v o m^8 := by
    rw [SieveDyadic.bits,pow_succ _ 7]
    linarith only [Nat.mul_le_mul_left (v o m^7) hv]
  refine he.trans ?_
  have hc := o.hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < o.c*(bits s m+1) by positivity)
  have hl := congrArg (fun q => q*(step s m*v o m^8)) o.slots
  have ht := Nat.mul_le_mul_right (o.c*v o m^8) (bounds o hm).2.1
  have hw := congrArg (fun q => o.P*step s m*q) (JointGrid.lengths o m).1
  have hs : k o m ≤ 2*o.c*freq o m := by
    have hh : 1 ≤ freq o m := by
      have := (weights o hm).2.1
      unfold freq order; omega
    rw [(weights o hm).2.2.2.1]
    linarith only [Nat.mul_le_mul_left o.c hh]
  have hi := Nat.mul_le_mul_right (o.P*step s m*(bits s m+1)) hs
  unfold Pbit
  linarith only [hl,ht,hw,hi,Nat.zero_le (o.c*s*step s m*v o m^8)]

set_option maxHeartbeats 850000 in
theorem plan (hm : 0 < m) :
    Ubit o m*(o.C*k o m)+(bits s m+1)*(slope o m-1) ≤ Hbit o m*k o m := by
  have he := Nat.mul_le_mul_left (bits s m+1) (Nat.sub_le (slope o m) 1)
  have hh := Nat.mul_le_mul_right (slope o m) (bounds o hm).2.1
  have hs := congrArg (fun q => step s m*q) (exacts o m).2.2
  have hl := congrArg (fun q => step s m*q*k o m) o.hH
  unfold Ubit Hbit
  linarith only [he,hh,hs,hl,Nat.zero_le (step s m*o.H*k o m)]

end BPSW.JointHeight
end

/- Adapted from BPSW.JointGrowth in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointGrowth

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)
include o

set_option maxHeartbeats 850000 in
theorem poly (a b : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*(bits s m+1)^b ≤ W s m := by
  filter_upwards [growth o.toParameters (↑(a*2^b:ℕ):ℝ) b,eventually_ge_atTop 1]
    with m hh hm
  have ht := (initial o.toParameters hm).2.1
  refine (Nat.mul_le_mul_left a (Nat.pow_le_pow_left
    (show bits s m+1 ≤ 2*bits s m by omega) b)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact_mod_cast hh

set_option maxHeartbeats 850000 in
theorem floor (hm : 0 < m) :
    m ≤ step s m ∧ step s m ≤ bits s m ∧ m ≤ W s m ∧ W s m ≤ v o m ∧
    v o m ≤ k o m ∧ 2*v o m^7+1 ≤ order o m := by
  have hs : 0 < s := by have := o.big; have := o.wide; omega
  obtain ⟨hw,_,hl,_⟩ := initial o.toParameters hm
  have he : step s m ≤ bits s m := by
    rw [(powers s m).1]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hr := (positive o).1
  have hv : W s m ≤ v o m := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have hk : v o m ≤ k o m := by
    rw [(JointGrid.lengths o m).2.1]
    have := o.hA
    exact (Nat.le_self_pow (by decide : 7 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨hl,he,hl.trans (Nat.lt_two_pow_self (n := step s m)).le,hv,hk,?_⟩
  have hc := o.hc
  have hA := o.hA
  have hr' : 3000*o.c ≤ mulR o := by
    have hh : 1 ≤ 24*s := by omega
    unfold mulR
    linarith only [Nat.mul_le_mul_left o.c hh,hc]
  have hu : 3000*o.c ≤ o.A*mulR o*W s m^100 :=
    (hr'.trans (Nat.le_mul_of_pos_left _ hA)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hi : 1 ≤ v o m^7 := Nat.one_le_pow _ _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*o.c by positivity)
  unfold order
  linarith only [(JointGrid.lengths o m).2,(exacts o m).2.1,
    Nat.mul_le_mul_right (v o m^7) hu,Nat.mul_le_mul_left o.c hi]

set_option maxHeartbeats 850000 in
theorem lower (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*k o m ≤ rho o m := by
  filter_upwards [eventually_ge_atTop (a*o.A*(64*4410000)),eventually_ge_atTop 1]
    with m hh hm
  obtain ⟨hl,he,_⟩ := floor o hm
  have hn : a*o.A*(64*4410000) ≤ bits s m+1 := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (bits s m))
  have hs := congrArg (fun q => a*q) (JointGrid.lengths o m).1
  have hv := congrArg (fun q => a*o.A*q) (exacts o m).1
  linarith only [hs,hv,Nat.mul_le_mul_right (rho o m) hn]

omit o in
set_option maxHeartbeats 850000 in
theorem far (a b : ℕ) :
    ∀ᶠ m : ℕ in atTop, a*m^b ≤ 2^m := by
  filter_upwards [SieveDyadic.dominates (a:ℝ) b] with m hh
  exact_mod_cast hh

set_option maxHeartbeats 850000 in
theorem grows :
    Tendsto (v o) atTop atTop ∧ Tendsto (k o) atTop atTop ∧ Tendsto (rho o) atTop atTop := by
  have hv : Tendsto (v o) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨_,_,hh,ht,_⟩ := floor o hm
    exact hh.trans ht
  have hk : Tendsto (k o) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hv
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (floor o hm).2.2.2.2.1
  refine ⟨hv,hk,tendsto_atTop_mono' atTop ?_ hk⟩
  filter_upwards [lower o 1] with m hm
  simpa only [one_mul] using hm

end BPSW.JointGrowth
end

/- Adapted from BPSW.JointRate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointRate

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

set_option maxHeartbeats 850000 in
theorem tag {w L n v k b : ℕ} (hw : 10 ≤ w) (hv : v ≤ w^101)
    (hk : k ≤ w^801) (hb : b ≤ w) (hn : n ≤ w) (hp : L ≤ w) :
    (8+2*L)*v^8+b*k+n+v^8 ≤ w^1000 ∧ 1+v+L*v^8+2*SieveDyadic.bits v ≤ w^1000 := by
  have hw' : 0 < w := by omega
  have he : v^8 ≤ w^808 := by
    rw [show 808 = 101*8 by decide,pow_mul]
    exact Nat.pow_le_pow_left hv _
  have hx : v^7 ≤ w^808 := (Nat.pow_le_pow_left hv 7).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right hw' (by decide))
  have hl : b*k ≤ w^808 := (Nat.mul_le_mul hb hk).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide))
  have hu : v ≤ w^808 := hv.trans (Nat.pow_le_pow_right hw' (by decide))
  have hh : w ≤ w^808 := Nat.le_self_pow (by decide) _
  have hy : L*v^8 ≤ w^809 := (Nat.mul_le_mul hp he).trans_eq (pow_succ' w 808).symm
  have ht : 10*w^809 ≤ w^1000 := (Nat.mul_le_mul_right _ hw).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide))
  have hi : 10*w^808 ≤ w^809 := (Nat.mul_le_mul_right _ hw).trans_eq (pow_succ' w 808).symm
  unfold SieveDyadic.bits
  constructor <;> linarith

set_option maxHeartbeats 850000 in
theorem master {w k B C S s : ℕ} (hw : 1 ≤ w) (hk : k ≤ w^801)
    (hL : 4000*B*S ≤ w) (hm : 16*s*(C+1) ≤ w) :
    16*s*((C*k+1)*(4000*B*S)) ≤ w^804 ∧ 12*(4*B*k)*S ≤ w^804 := by
  have hw' : 0 < w := hw
  have hc : C*k+1 ≤ (C+1)*w^801 := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.one_le_pow _ _ hw')
  constructor
  · refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hL)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul_right w (Nat.mul_le_mul_right _ hm)).trans
      (by rw [← pow_succ',← pow_succ]; exact Nat.pow_le_pow_right hw' (by decide))
  calc
    _ ≤ (4000*B*S)*k := by linarith only [Nat.zero_le (B*S*k)]
    _ ≤ w*w^801 := Nat.mul_le_mul hL hk
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right hw' (by decide)

end BPSW.JointRate
end

/- Adapted from BPSW.JointTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.BoxDyadic BPSW.NumberBase BPSW.NumberFloor BPSW.NumberScalars BPSW.NumberOuter

namespace BPSW.JointTail

open BPSW.JointBase BPSW.JointGrid
variable {s d r m : ℕ} (o : Base s d r)

open BPSW.JointGrowth

set_option maxHeartbeats 850000 in
def rest (s d C : ℕ) := 6+1+2*16*s*(C+1)*4000+2*d*16*s*(C+1)*4000

set_option maxHeartbeats 850000 in
structure Basic (o : Base s d r) (m : ℕ) : Prop where
  hm : 1 ≤ m
  hw : 10 ≤ W s m
  hv : 4 ≤ v o m
  hrest : rest s d o.C ≤ step s m
  hn : bits s m + 1 ≤ W s m
  hp : Pbit o m ≤ W s m
  hk : W s m^800 ≤ k o m
  hbig : k o m ≤ W s m^801
  hv' : v o m ≤ W s m^101
  tag : win o m+Hbit o m*k o m+(bits s m+1)+v o m^8 ≤ W s m^1000
  idx : 1+v o m+amb o*v o m^8+2*SieveDyadic.bits (v o m) ≤ W s m^1000
  rate : 4000*o.B*tower (s := s) m ≤ W s m
  diagonal : JointGrid.idx o m ≤ W s m^804
  small : 12*(4*o.B*k o m)*tower (s := s) m ≤ W s m^804

set_option maxHeartbeats 850000 in
theorem basic : ∀ᶠ m : ℕ in atTop, Basic o m := by
  filter_upwards [eventually_ge_atTop 10,eventually_ge_atTop (rest s d o.C),
    eventually_ge_atTop (amb o),eventually_ge_atTop (16*s*(o.C+1)),
    poly o 1 1,poly o o.P 1,poly o (mulR o) 1,poly o (4000*o.B) (24*s),
    NumberSample.growth o.toParameters (positive o).2.1 1] with
    m hm hr hl hj hn hp hv ht hk
  obtain ⟨hstep,he,hw,hwv,hvk,_⟩ := JointGrowth.floor o (show 0 < m by omega)
  rw [pow_one,one_mul] at hn
  rw [pow_one] at hp hv
  have hp' : Pbit o m ≤ W s m :=
    (Nat.mul_le_mul_left o.P (he.trans (Nat.le_succ _))).trans hp
  have hv' : v o m ≤ W s m^101 := by
    rw [v,pow_succ' _ 100]
    exact Nat.mul_le_mul_right _ hv
  have hh : Hbit o m ≤ W s m := by
    have := (JointHeight.bounds o (show 0 < m by omega)).2.2.2.2.1
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) o.hc)).trans
      (this.trans hp')
  have he' := JointRate.tag (hm.trans hw) hv' hk.2.1 hh hn (hl.trans hw)
  have hc := JointRate.master (show 1 ≤ W s m by omega) hk.2.1 ht (hj.trans hw)
  exact ⟨by omega,hm.trans hw,by omega,hr.trans hstep,hn,hp',hk.1,hk.2.1,hv',
    he'.1,he'.2,ht,hc.1,hc.2⟩

set_option maxHeartbeats 850000 in
structure Further (o : Base s d r) (m : ℕ) : Prop where
  hv : v o m^30 ≤ 2^v o m
  hK : amb o ≤ v o m
  hw : win o m+1 ≤ 2^v o m
  hr : win o m+1 ≤ 2^rho o m
  hB : 4*(4*4410000)+2 ≤ rho o m
  hsum : 100*k o m ≤ 2^k o m
  hρ : 2*(o.C+1)*k o m ≤ rho o m
  hsize : 2*v o m+2 ≤ k o m

set_option maxHeartbeats 850000 in
theorem further : ∀ᶠ m : ℕ in atTop, Further o m := by
  obtain ⟨hv,hk,hr⟩ := grows o
  filter_upwards [hv.eventually (far 1 30),hv.eventually (eventually_ge_atTop (amb o)),
    hv.eventually (far (8+2*amb o+1) 8),
    hr.eventually (far ((8+2*amb o)*(64*4410000)+1) 1),
    hr.eventually (eventually_ge_atTop (4*(4*4410000)+2)),hk.eventually (far 100 1),
    lower o (2*(o.C+1)),basic o] with m hv' hA h1 h2 h3 h4 h5 h
  rw [one_mul] at hv'
  rw [pow_one] at h2 h4
  have he := h.hv
  have ht := (JointGrowth.floor o h.hm).2.2.2.2.2
  have hu := (weights o h.hm).2.2.2.1
  have ho : freq o m+1 ≤ k o m := by
    exact (Nat.le_mul_of_pos_left _ o.hc).trans_eq hu.symm
  refine ⟨hv',hA,?_,?_,h3,h4,h5,?_⟩
  · rw [win]
    linarith only [h1,Nat.one_le_pow 8 (v o m) (by omega)]
  · rw [win,(exacts o m).1]
    linarith only [h2,h3]
  · have := Nat.le_self_pow (by decide : 7 ≠ 0) (v o m)
    unfold freq at ho
    omega

end BPSW.JointTail
end

