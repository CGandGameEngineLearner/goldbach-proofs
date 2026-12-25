import Conjectures.Goldbach.DswBreachCut.QuotientBound

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Refined
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

variable {j : ℕ} {S : Finset (M F z)}
open DswBreach.Transfer (outer rightRate adjusted)
open DswBreach.Overlap (Extra admissible pairs paired adjusted_eq adjustedSum patchSum split_main patch_total overhead absorb_positive energy_bound lift_energy)


structure Sector (n z Y H c v w b k M : ℕ) (e : ℝ) : Prop where
  short : H < z
  pos : 0 < H
  dual : b+k+1+v = 2*z+Y+w
  relation : z+Y+w+v = n+H
  freq : b ≤ Y
  cap : H+b ≤ 2*z
  fit : Low.Fit z H b M
  small : 2*k+1 ≤ z
  low : b ≤ H+z
  order : c ≤ v
  wide : H ≤ v+(k+1)
  diagonal : (z:ℝ)+Y+(v+((k:ℝ)+1))+H+1000*e ≤ 2*z+Y+c
  zero : 2*(z:ℝ)+2*H+Y+w+1000*e ≤ (b:ℝ)+2*z+Y+c
  margin : (M:ℝ)+max 0 (((n:ℝ)+1+3*k)/2-2*z)+1000*e ≤ 2*(Y:ℝ)+2*c-z-3*H-n
  extra : 2*(H:ℝ)+k+1000*e ≤ c
  shift : (v:ℝ)+w+H+k+1+1000*e ≤ z+c

namespace Sector
variable {w : ℕ}

lemma sizes (a : Sector n z Y H c V₀ w b k M₀ e) :
    z ≤ n ∧ Y ≤ n ∧ H ≤ n ∧ b ≤ n ∧ V₀ ≤ n ∧ w ≤ n ∧ k ≤ n := by
  have := a.relation
  have := a.dual
  have := a.short
  have := a.freq
  have := a.small
  have := a.wide
  omega

omit [Fintype F] in
lemma lengths (a : Sector n z Y H c V₀ w b k M₀ e)
    (hrs : r+s < b) (hsk : s ≤ k) (hd : h.natDegree ≤ n) :
    ∃ d f K : ℕ, d+(r+s) = 2*z+w+Y ∧ f+2*r+1 = z+H+(b-s) ∧
      h.natDegree+K = n+1 ∧ k-s+1+K+f+h.natDegree = 2*d := by
  have := a.relation
  have := a.dual
  have := a.low
  have := a.freq
  refine ⟨2*z+w+Y-(r+s),z+H+(b-s)-(2*r+1),n+1-h.natDegree,?_⟩
  omega

lemma power (a : Sector n z Y H c V₀ w b k M₀ e)
    {q : ℝ} (hq : 1 < q) (he : 1 ≤ e) (hrs : r+s < b) (hf : f+2*r+1 = z+H+(b-s)) :
    (q^(r+k))^2*(q^(2*z+r)*q^(rightRate n z k+3*e)*
        q^(((2*z+f+2*H+(b-s)-r+M₀:ℕ):ℝ)+100*e)) ≤
      (q^((b:ℝ)+k+2*z+Y+c-202*e-s))^2 := by
  have hq₀ := zero_lt_one.trans hq
  have hf' : (f:ℝ)+2*r+1 = z+H+((b-s:ℕ):ℝ) := by exact_mod_cast hf
  rw [Nat.cast_sub (show s ≤ b by omega)] at hf'
  rw [← Real.rpow_natCast q (r+k),← Real.rpow_mul_natCast hq₀.le,
    ← Real.rpow_natCast q (2*z+r),← Real.rpow_add hq₀,← Real.rpow_add hq₀,
    ← Real.rpow_add hq₀,← Real.rpow_mul_natCast hq₀.le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  rw [Nat.cast_add (2*z+f+2*H+(b-s)-r),Nat.cast_sub (show r ≤ 2*z+f+2*H+(b-s) by omega)]
  push_cast
  rw [Nat.cast_sub (show s ≤ b by omega)]
  unfold rightRate
  linarith only [hf',a.margin,he]

end Sector


lemma patch_cost (bud : Budget F n e B) :
    (B:ℝ)+(B:ℝ)^4 ≤ (Fintype.card F:ℝ)^(5*e) := by
  let q := (Fintype.card F:ℝ)
  let x := q^e
  have hx : (B:ℝ) ≤ x := bud.bound
  have h3 : 3 ≤ x := bud.constant
  have ht : 1 ≤ x := by linarith
  rw [mul_comm (5:ℝ),← show ((5:ℕ):ℝ) = 5 by norm_num,Real.rpow_mul_natCast (by positivity)]
  apply le_trans (add_le_add (hx.trans (le_self_pow₀ ht (by decide : (4:ℕ) ≠ 0)))
    (pow_le_pow_left₀ (by positivity) hx 4))
  rw [← two_mul,pow_succ _ 4,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by change 2 ≤ x;linarith) (by positivity)


variable (a : Sector n z Y H c V₀ W.natDegree b k M₀ e)
variable (ha : admissible S j h) (ex : Extra z H b k j)
include a ha ex

theorem fixed (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hd : h.natDegree ≤ n) (hrs : r+s < b) (hsk : s ≤ k) (J : M F s) :
    ‖∑ p ∈ pairs S, ∑ D : M F r, adjusted ψ Y H b k W h p J D‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-202*e-s) := by
  obtain ⟨d,f,K,hd',hf,hK,heq⟩ := a.lengths hrs hsk hd
  obtain ⟨hz,_,_,hb,_,hw',_⟩ := a.sizes
  have hk := a.small
  have ⟨h₁,h₂,h₃,h₄⟩ := ex
  have hp := paired ha bud hr a.fit hψ ho hw hh hhw hw' hz hb h₂ h₃ hrs hsk (by omega) h₁ hf hK heq J
  rw [sum_congr rfl (fun p h₁ => sum_congr rfl (fun D _ =>
    adjusted_eq hψ hw ha h₁ D J a.freq ex.small hrs hsk hd' hf))]
  simp only [← mul_sum]
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hm := mul_le_of_le_one_left (show 0 ≤ (Fintype.card F:ℝ)^(r+k) by positivity)
    (norm_moebius_le_one J.val)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hm 2) hp
    (sq_nonneg _) (by positivity)).trans
    (a.power (Nat.one_lt_cast.mpr Fintype.one_lt_card) bud.unit hrs hf)


/- Sum the two degree ranges as in Cusp.main_bound. -/
theorem adjusted_bound (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n) :
    ‖adjustedSum ψ z Y H b k S W h‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-200*e) := by
  let q := (Fintype.card F:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let A := (b:ℝ)+k+2*z+Y+c-202*e
  have hsum (r : ℕ) (_ : r ∈ range b) (s : ℕ) (hs : s ∈ range (min (k+1) (b-r))) :
      ‖∑ J : M F s, ∑ p ∈ pairs S, ∑ D : M F r,
        adjusted ψ Y H b k W h p J D‖ ≤ q^A := by
    have hlt := mem_range.mp hs
    refine (sum_monic _ _ (show 0 ≤ q^(A-s) by positivity) (fun J _ =>
      fixed a ha ex bud hr hψ ho hw hh hhw hd (by omega) (by omega) J)).trans_eq ?_
    change q^s*q^(A-s) = q^A
    rw [← Real.rpow_natCast q s,← Real.rpow_add hq]
    congr 1
    ring
  have hb : (b:ℝ) ≤ q^e :=
    (Nat.cast_le.mpr a.sizes.2.2.2.1).trans bud.count
  unfold adjustedSum
  refine (sum_tame _ _ (q^e*q^A) (fun r hr => ?_)).trans ?_
  · refine (sum_tame _ _ _ (hsum r hr)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [card_range]
    exact (Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.sub_le _ _))).trans hb
  · rw [card_range]
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hq,← Real.rpow_add hq]
    change q^_ = q^_
    congr 1
    unfold A
    ring

omit ha ex
omit [Fintype F] in
lemma shift_length (he : 1 ≤ e) :
    ∃ σ : ℕ, σ+2*H+k ≤ V₀ ∧ σ+W.natDegree+H+k+1 ≤ z ∧
      (V₀:ℝ)+210*e ≤ σ+c := by
  let u := ⌈210*e⌉₊
  have hu : 210*e ≤ u := Nat.le_ceil _
  have ht : (u:ℝ) < 210*e+1 := Nat.ceil_lt_add_one (by linarith)
  have hx := a.order
  have h1 : u+2*H+k ≤ c := by
    exact_mod_cast (show (u:ℝ)+2*H+k ≤ c by linarith only [a.extra,ht,he])
  have h2 : V₀+u+W.natDegree+H+k+1 ≤ z+c := by
    exact_mod_cast (show (V₀:ℝ)+u+W.natDegree+H+k+1 ≤ z+c by
      linarith only [a.shift,ht,he])
  refine ⟨V₀+u-c,by omega,by omega,?_⟩
  rw [Nat.cast_sub (by omega : c ≤ V₀+u),Nat.cast_add]
  linarith only [hu]


lemma detected_bound (bud : Budget F n e B) (hψ : ψ ≠ 1) (hw : W.Monic)
    (hh : h ≠ 0) (hd : h.natDegree ≤ n) {b' : ℕ} (hb' : b' ≤ b) :
    ‖Duplicates.total ψ z Y H b' k W h (pairs S)‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-200*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  obtain ⟨σ,h₁,h₂,h₃⟩ := shift_length a bud.unit
  have hh₁ := a.dual
  have hz := a.short
  have hd₀ := a.sizes
  let v := V₀+b-b'
  have hv : v+b' = V₀+b := by unfold v;omega
  have h₄ : k+b'+(v+2*z+Y-σ)+σ = k+b+V₀+2*z+Y := by omega
  apply le_trans (Refined.average_bound (v := v) (d := z+W.natDegree+Y-H)
    (pairs S) hw (by omega) (by omega) (by omega) (by omega) (by omega) hh bud.loss (by omega)
    hψ (by omega) h₂)
  apply le_trans (mul_le_mul_of_nonneg_right (patch_cost bud) (by positivity))
  rw [← Real.rpow_natCast _ (k+b'+(v+2*z+Y-σ)),← Real.rpow_add (zero_lt_one.trans hq)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have h5 : ((k+b'+(v+2*z+Y-σ):ℕ):ℝ)+σ = (k:ℝ)+b+V₀+2*z+Y := by exact_mod_cast h₄
  linarith only [h5,h₃,bud.unit]

include ha ex in
theorem main_bound (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n) :
    ‖Overlap.mainTerm ψ z Y H b k S W h‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-198*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  let q : ℝ := Fintype.card F
  let m := (b:ℝ)+k+2*z+Y+c-200*e
  rw [split_main,patch_total hψ hw]
  apply le_trans (norm_add_le ..)
  apply le_trans (add_le_add (adjusted_bound a ha ex bud hr hψ ho hw hh hhw hd)
    ((norm_sub_le ..).trans (add_le_add (detected_bound (S := S) a bud hψ hw hh hd le_rfl)
      (detected_bound (S := S) a bud hψ hw hh hd (Nat.zero_le _)))))
  change q^m+(q^m+q^m) ≤ _
  rw [show q^m+(q^m+q^m) = 3*q^m by ring]
  apply le_trans (mul_le_mul_of_nonneg_right bud.constant (by unfold q;positivity))
  unfold q
  rw [← Real.rpow_add (zero_lt_one.trans hq)]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  unfold m
  linarith only [bud.unit]


omit a
include a in
theorem energy_estimate (ha : admissible S j h) (ex : Extra z H b k j)
    (hje : z ≤ j+H) (hL : z+H ≤ V₀+(k+1)) (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n) :
    Overlap.energy ψ z Y H V₀ S W h ≤ (Fintype.card F:ℝ)^(2*(z:ℝ)+Y+c-2*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hD : overhead B ≤ (Fintype.card F:ℝ)^(94*e) := by
    let A := (Fintype.card F:ℝ)^e
    have h₁ := Low.Cap.num3 bud.constant (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
    have h₃ := Low.Cap.num3 bud.constant (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    have h₈ := Low.Cap.num3 bud.constant (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
    have hB := Low.Cap.small bud.constant (by positivity) bud.bound
    have hv := (h₃.prod (hB.power 2)).plus ((h₈.prod (hB.power 2)).prod (h₁.plus hB))
    rw [mul_comm 94,← show ((94:ℕ):ℝ) = 94 by norm_num,Real.rpow_mul_natCast (by positivity)]
    exact hv.raise (by decide)
  refine absorb_positive a.diagonal a.zero bud.unit hq bud.constant hD
    (Overlap.central_bound ha hψ hw hh bud hd a.sizes.1 a.short.le Y)
    (main_bound a ha ex bud hr hψ ho hw hh hhw hd) ?_
  have hs := a.sizes
  have hm := a.dual
  have hl := a.low
  have hk := a.small
  have ht := energy_bound ha hw hψ bud a.pos a.short ex.small
    hL (by omega) (by omega) (show b+V₀+(k+1) = 2*z+Y+W.natDegree by omega) hje (by omega) hh
  rw [pow_add _ k,mul_left_comm] at ht
  simpa only [Real.rpow_natCast,← Nat.cast_one (R := ℝ),← Nat.cast_add] using ht

theorem amplitude_estimate {T : F[X]}
    (ha : Sector n z Y H c (T.natDegree+c) W.natDegree b k M₀ e)
    (hs : admissible S j h) (ex : Extra z H b k j)
    (hje : z ≤ j+H) (hL : z+H ≤ T.natDegree+c+(k+1)) (bud : Budget F n e B) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (ho : Odd (Fintype.card F))
    (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W) (hd : h.natDegree ≤ n)
    (ht : T.Monic) (g : M F Y × M F c → ℂ) (hg : ∀ i ∈ outer Y c W h, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ outer Y c W h, g i * Overlap.response ψ z H S W h i.1.val (T*i.2.val)‖ ≤
      (Fintype.card F:ℝ)^(-e) * (Fintype.card F:ℝ)^(z+Y+c) := by
  have hv := energy_estimate ha hs ex hje hL bud hr hψ ho hw hh hhw hd
  have hp : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply (lift_energy ψ z Y H c S ht g hg).trans
  apply (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq
  rw [← Real.rpow_natCast _ (Y+c),← Real.rpow_natCast _ (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
  congr 1
  push_cast
  ring

end DswBreach.Refined
