import Mathlib
import Conjectures.TriangleLogSaving.Gf05
open scoped Classical
open Finset Filter
namespace SevenPrimes

private theorem logs {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, B * Real.log x ^ 7 ≤ x^r := by
  have h := (isLittleO_log_rpow_rpow_atTop 7 hr).const_mul_left B
  filter_upwards [h.def (by norm_num : (0:ℝ) < 1),eventually_ge_atTop (0:ℝ)] with x hx hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hp r),one_mul] at hx
  have he : Real.log x ^ (7:ℝ) = Real.log x ^ (7:ℕ) := by
    simp
  rw [he] at hx
  exact (le_abs_self _).trans hx

set_option maxHeartbeats 1200000 in
private theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1024 ≤ n → ∀ D : Finset ℤ, D.card = 7 →
    ∀ T : Finset ℕ, (∀ x ∈ T, x ≤ n ∧ ∀ a ∈ D, |a| ≤ 2*(n:ℤ) ∧
      ((x:ℤ)+a).natAbs.Prime ∧ n ≤ 4*((x:ℤ)+a).natAbs) →
    (T.card:ℝ) * Real.log n ^ ((7:ℝ)-ε) ≤ n := by
  obtain ⟨C,hC,N,hN⟩ := SiftGU.tupleSieve
  have grow : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, grow.eventually_ge_atTop 512,
    grow.eventually (logs he (8*(224*C)^7)),
    tendsto_natCast_atTop_atTop.eventually (logs (by norm_num : (0:ℝ) < 1/2) 2)]
    with n hn hL hmain herr
  intro hn' D hD T hT
  have nn : (1024:ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : 0 < (n:ℝ) := by linarith
  let L := Real.log n
  let y := ⌊Real.exp (L/224)⌋₊
  have hl : 512 ≤ L := hL
  have lp : 1 < L := by linarith
  have hln := Real.log_pos lp
  have ht : 0 < L/224 := by linarith
  have hy : 2 ≤ y := by
    apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    norm_num
    linarith [Real.add_one_le_exp (L/224)]
  have hyl : L/224 ≤ Real.log ((y:ℝ)+1) := by
    rw [← Real.exp_le_exp,Real.exp_log (by positivity : (0:ℝ) < y+1)]
    exact (Nat.lt_floor_add_one (Real.exp (L/224))).le
  have hyp : (y:ℝ)^112 ≤ Real.sqrt n := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg y)
      (Nat.floor_le (Real.exp_pos (L/224)).le) 112).trans ?_
    rw [← Real.exp_nat_mul,show (↑(112:ℕ):ℝ) * (L/224) = L/2 by norm_num;ring,Real.exp_half]
    exact le_of_eq (by rw [show L = Real.log n from rfl, Real.exp_log hn0])
  have y4 : 4*y < n := by
    have yh : (y:ℝ) ≤ Real.sqrt n :=
      (le_self_pow₀ (by exact_mod_cast (show 1 ≤ y by omega)) (by decide : 112 ≠ 0)).trans hyp
    have hsq := Real.sq_sqrt hn0.le
    have h : 4*(y:ℝ) < n := by linarith only [nn,yh,hsq,sq_nonneg (Real.sqrt (n:ℝ)-4)]
    exact_mod_cast h
  rcases T.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have h7 : (D.card:ℝ) ≤ Real.sqrt L := by
    rw [hD,Real.le_sqrt (by positivity) (by linarith : 0 ≤ L)]
    norm_num
    linarith
  have hs := hN n hn D (card_pos.mp (by omega)) h7
    (fun a ha => (hT x hx).2 a ha |>.1) y hy T (by
      intro z hz
      refine ⟨(hT z hz).1,?_⟩
      intro a ha p hp hd
      obtain ⟨_,hp',hle⟩ := (hT z hz).2 a ha
      obtain ⟨hy',hp0⟩ := Nat.mem_primesLE.mp hp
      have hd' : p ∣ ((z:ℤ)+a).natAbs := by
        rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs]
        exact hd
      rcases (Nat.dvd_prime hp').mp hd' with h|h
      · exact hp0.ne_one h
      omega)
  rw [hD,show 16*7 = 112 by decide] at hs
  have hlog := ht.trans_le hyl
  have hu : C * Real.log L / Real.log ((y:ℝ)+1) ≤ C * Real.log L / (L/224) :=
    div_le_div_of_nonneg_left (by positivity) ht hyl
  have hc : (T.card:ℝ) ≤ 4*n*(C*Real.log L/(L/224))^7+Real.sqrt n :=
    hs.trans (add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu 7) (by positivity)) hyp)
  have hl0 : 0 < L := by linarith
  have hlpow : 1 ≤ L^ε := Real.one_le_rpow lp.le he.le
  have hl7 : L^((7:ℝ)-ε) = L^(7:ℕ) / L^ε := by
    rw [Real.rpow_sub hl0]
    norm_cast
  have hh : 8*(224*C)^7*Real.log L ^ 7 ≤ L^ε := hmain
  have hh' : 2*L^7 ≤ Real.sqrt n := by rw [Real.sqrt_eq_rpow];exact herr
  change _ * L^((7:ℝ)-ε) ≤ _
  rw [hl7]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ L^7 / L^ε)).trans ?_
  rw [add_mul]
  have h1 : 4*(n:ℝ)*(C*Real.log L/(L/224))^7 * (L^7/L^ε) ≤ (n:ℝ)/2 := by
    field_simp
    nlinarith only [hh]
  have h2 : Real.sqrt n * (L^7/L^ε) ≤ (n:ℝ)/2 := by
    have h' := div_le_self (by positivity : 0 ≤ L^7) hlpow
    apply (mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)).trans
    linarith only [Real.sq_sqrt hn0.le,mul_le_mul_of_nonneg_left hh' (Real.sqrt_nonneg (n:ℝ))]
  linarith only [h1,h2]

private def sites (n : ℕ) (d e s : ℤ) : Finset ℤ :=
  {-d, -d+e, -d-n, -d+e-n, -d+s-n, -d+e+s-n, -(n:ℤ)}

set_option maxHeartbeats 2400000 in
private theorem seven {n x p r q t : ℕ} {d e s : ℤ}
    (xp : (x:ℤ) = p+d) (xr : (r:ℤ) = p+e) (pq : (p:ℤ)+s = q) (rt : (r:ℤ)+s = t)
    (pr : p ≠ r) (pq' : p ≠ q) (pt : p ≠ t) (rq : r ≠ q) (rt' : r ≠ t)
    (x1 : x ≠ p) (x2 : x ≠ r) (x3 : x ≠ q) (x4 : x ≠ t)
    (px : 2*x < n) (pp : n ≤ 4*p ∧ 2*p < n) (rr : n ≤ 4*r ∧ 2*r < n)
    (qq : 2*q < n) (tt : 2*t < n)
    (hp : p.Prime) (hr : r.Prime)
    (h1 : (n-x).Prime) (h2 : (n-p).Prime) (h3 : (n-r).Prime)
    (h4 : (n-q).Prime) (h5 : (n-t).Prime) :
    (sites n d e s).card = 7 ∧ x ≤ n ∧
    ∀ a ∈ sites n d e s, |a| ≤ 2*(n:ℤ) ∧
      ((x:ℤ)+a).natAbs.Prime ∧ n ≤ 4*((x:ℤ)+a).natAbs := by
  constructor
  · unfold sites
    simp (disch := (simp only [mem_insert,mem_singleton];omega)) only
      [card_insert_of_notMem,card_singleton]
  refine ⟨by omega,?_⟩
  intro a ha
  simp only [sites,mem_insert,mem_singleton] at ha
  have hz : ((x:ℤ)+a).natAbs = p ∨ ((x:ℤ)+a).natAbs = r ∨
      ((x:ℤ)+a).natAbs = n-p ∨ ((x:ℤ)+a).natAbs = n-r ∨
      ((x:ℤ)+a).natAbs = n-q ∨ ((x:ℤ)+a).natAbs = n-t ∨ ((x:ℤ)+a).natAbs = n-x := by omega
  refine ⟨by rw [abs_le];omega,?_,by omega⟩
  rcases hz with z|z|z|z|z|z|z <;> rw [z] <;> assumption

private theorem pair {P : Finset ℕ} {C : Finset ℤ} {v : ℤ → ℝ}
    (hv : ∀ z : ℤ, 0 ≤ ∑ j ∈ C, if ∃ p ∈ P, z = (p:ℤ)+j then v j else 0)
    {j : ℤ} (hj : j ∈ C) (hn : v j < 0) (p : ℕ) (hp : p ∈ P) :
    ∃ c ∈ C, ∃ r ∈ P, p ≠ r ∧ (r:ℤ) = p+(j-c) := by
  classical
  by_contra he
  have h := hv (p+j)
  rw [sum_eq_single_of_mem j hj,ite_eq_left (show ∃ r ∈ P, (p:ℤ)+j = (r:ℤ)+j from
    ⟨p,hp,rfl⟩)] at h
  · exact hn.not_ge h
  intro c hc hc'
  apply ite_eq_right
  rintro ⟨r,hr,hr'⟩
  exact he ⟨c,hc,r,hr,by omega,by omega⟩

end SevenPrimes
open SevenPrimes
set_option maxHeartbeats 2600000 in

theorem Conjectures.TriangleLogSaving.Gq07 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
∀ C D : Finset ℤ, ∀ v : ℤ → ℝ,
 let coeff := fun z : ℤ => ∑ j ∈ C, if ∃ p ∈ P, z = (p:ℤ)+j then v j else 0
 (∀ z : ℤ, 0 ≤ coeff z) → (∃ j ∈ C, v j < 0) →
 let R := (E ∩ B).filter fun x => ∃ j ∈ D, ∃ p ∈ P, (x:ℤ) = (p:ℤ)+j
 (R.card:ℝ)*L^((7:ℝ)-ε) ≤ (C.card:ℝ)*D.card*n) := by
  classical
  intro ε he
  obtain ⟨N,hN⟩ := uniform ε he
  refine ⟨N,?_⟩
  intro n hn hn' _ L I A B U P Q _ ha hb hd s _ hshift E C D v coeff hpos hneg R
  obtain ⟨j,hj,hj'⟩ := hneg
  let T := fun z : ℤ × ℤ => (E ∩ B).filter fun x : ℕ =>
    ∃ p ∈ P, (x:ℤ) = p+z.2 ∧ ∃ r ∈ P, p ≠ r ∧ (r:ℤ) = p+(j-z.1)
  let Z := C ×ˢ D
  have hcover : R ⊆ (Z.biUnion T).image (fun w : ℕ => (w:ℤ)) := by
    intro x hx
    obtain ⟨hxb,d,hd',p,hp,e⟩ := mem_filter.mp hx
    obtain ⟨c,hc,r,hr,ne,er⟩ := pair (P := P) (C := C) (v := v) hpos hj hj' p hp
    have hxw : ∃ w ∈ E ∩ B, (w:ℤ) = x := by
      let _ : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
      change x ∈ (E ∩ B).sup (fun w : ℕ => {(w:ℤ)}) at hxb
      rw [Finset.sup_eq_biUnion] at hxb
      obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hxb
      exact ⟨w,hw,(mem_singleton.mp hw').symm⟩
    obtain ⟨w,hw,hwx⟩ := hxw
    refine mem_image.mpr ⟨w,?_,hwx⟩
    exact mem_biUnion.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd'⟩,
      mem_filter.mpr ⟨hw,p,hp,hwx.trans e,r,hr,ne,er⟩⟩
  have bound (z : ℤ × ℤ) : ((T z).card:ℝ) * L^((7:ℝ)-ε) ≤ n := by
    let Δ := sites n z.2 (j-z.1) s
    have hh (x : ℕ) (hx : x ∈ T z) :
        Δ.card = 7 ∧ x ≤ n ∧ ∀ a ∈ Δ, |a| ≤ 2*(n:ℤ) ∧
          ((x:ℤ)+a).natAbs.Prime ∧ n ≤ 4*((x:ℤ)+a).natAbs := by
      obtain ⟨hxb,p,hp,ex,r,hr,ne,er⟩ := mem_filter.mp hx
      obtain ⟨hxe,hx'⟩ := mem_inter.mp hxb
      obtain ⟨q,hq,eq⟩ := (hshift _).mp ⟨p,hp,rfl⟩
      obtain ⟨t,ht,et⟩ := (hshift _).mp ⟨r,hr,rfl⟩
      have diff (a b : ℕ) (a' : a ∈ P) (b' : b ∈ Q) : a ≠ b :=
        fun e => disjoint_left.mp hd b' (e ▸ ha a')
      have xp (a : ℕ) (a' : a ∈ P) : x ≠ a := fun e =>
        (mem_sdiff.mp hxe).2 (mem_union_left _ (mem_union_right _ (e.symm ▸ a')))
      have xq (a : ℕ) (a' : a ∈ Q) : x ≠ a := fun e =>
        (mem_sdiff.mp hxe).2 (mem_union_right _ (e.symm ▸ a'))
      have pb := mem_filter.mp (hb (mem_union_left _ hp))
      have rb := mem_filter.mp (hb (mem_union_left _ hr))
      have qb := mem_filter.mp (hb (mem_union_right _ hq))
      have tb := mem_filter.mp (hb (mem_union_right _ ht))
      have xb := mem_filter.mp hx'
      exact seven ex er eq et ne (diff _ _ hp hq) (diff _ _ hp ht)
        (diff _ _ hr hq) (diff _ _ hr ht) (xp _ hp) (xp _ hr) (xq _ hq) (xq _ ht)
        (mem_filter.mp xb.1).2.2 (mem_filter.mp pb.1).2 (mem_filter.mp rb.1).2
        (mem_filter.mp qb.1).2.2 (mem_filter.mp tb.1).2.2
        (mem_filter.mp (ha hp)).2 (mem_filter.mp (ha hr)).2 xb.2 pb.2 rb.2 qb.2 tb.2
    rcases (T z).eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    exact hN n hn hn' Δ (hh x hx).1 (T z) fun a ha => (hh a ha).2
  have hc : R.card ≤ ∑ z ∈ Z, (T z).card := (card_le_card hcover).trans (card_image_le.trans card_biUnion_le)
  have hl : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ (∑ z ∈ Z, ((T z).card:ℝ)) * L^((7:ℝ)-ε) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.rpow_nonneg hl _)
    _ = ∑ z ∈ Z, ((T z).card:ℝ) * L^((7:ℝ)-ε) := sum_mul _ _ _
    _ ≤ ∑ _z ∈ Z, (n:ℝ) := sum_le_sum fun z _ => bound z
    _ = _ := by simp [Z,card_product]
