import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STInner
namespace ST
open NumberField NumberField.Units
namespace Cb
open Ideal
variable {K : Type} [Field K] [NumberField K]
lemma fifthByOrd (I : Ideal (𝓞 K))
    (h : ∀ P : Ideal (𝓞 K), Prime P → 5 ∣ multiplicity P I) :
    ∃ J : Ideal (𝓞 K), J^5=I := by
  classical
  induction I using (measure (fun I : Ideal (𝓞 K) => absNorm I)).wf.induction with
  | h I ih =>
    by_cases h0 : I=0
    · exact ⟨0, by rw [h0,zero_pow (by decide : 5 ≠ 0)]⟩
    by_cases hu : IsUnit I
    · exact ⟨1, by rw [one_pow,Ideal.one_eq_top,Ideal.isUnit_iff.mp hu]⟩
    obtain ⟨P,hP',hPI⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
    have hP := hP'.prime
    have hp := multiplicity_pos_of_dvd hPI (.of_prime_left hP h0)
    obtain ⟨T,ht⟩ := pow_dvd_of_le_multiplicity (Nat.le_of_dvd hp (h P hP))
    have hn : P^5*T ≠ 0 := ht ▸ h0
    have hs : absNorm T < absNorm I := by
      have h1 : 1 < absNorm P := by
        have x : absNorm P ≠ 0 := absNorm_eq_zero_iff.not.mpr hP.ne_zero
        have y : absNorm P ≠ 1 := absNorm_eq_one_iff.not.mpr (Ideal.isUnit_iff.not.mp hP.not_isUnit)
        omega
      rw [ht,map_mul,map_pow]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero
        (absNorm_eq_zero_iff.not.mpr (right_ne_zero_of_mul hn))) (one_lt_pow₀ h1 (by decide))
    obtain ⟨J,hJ⟩ := ih T hs (by
      intro Q hQ
      have a := h Q hQ
      rw [ht,multiplicity_mul hQ (.of_prime_left hQ hn),multiplicity_pow hQ] at a
      omega)
    exact ⟨P*J,by rw [mul_pow,hJ,← ht]⟩

abbrev prI (z : 𝓞 K) := span ({z} : Set (𝓞 K))
noncomputable abbrev ordI (P : Ideal (𝓞 K)) (z : 𝓞 K) := multiplicity P (prI z)
lemma memOrd (P : Ideal (𝓞 K)) (hp : Prime P) {z : 𝓞 K} (hz : z ≠ 0) (n : ℕ) :
    z ∈ P^n ↔ n ≤ ordI P z := by
  rw [← span_singleton_le_iff_mem,← Ideal.dvd_iff_le]
  exact (FiniteMultiplicity.of_prime_left hp (mt span_singleton_eq_bot.mp hz)).pow_dvd_iff_le_multiplicity

lemma ordSum (P : Ideal (𝓞 K)) (hp : Prime P) {x y t : 𝓞 K} (ht : t ≠ 0)
    (he : x*y=t^5) : ordI P x + ordI P y = 5 * ordI P t := by
  have h : prI x * prI y = prI t ^ 5 := by
    rw [prI,prI,prI,span_singleton_mul_span_singleton,span_singleton_pow,he]
  have hn : prI x * prI y ≠ 0 := by rw [h];exact pow_ne_zero _ (mt span_singleton_eq_bot.mp ht)
  unfold ordI
  rw [← multiplicity_mul hp (.of_prime_left hp hn),h,multiplicity_pow hp]

lemma ordAdd (P : Ideal (𝓞 K)) (hp : Prime P) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordI P (x*y) = ordI P x + ordI P y := by
  unfold ordI prI
  rw [← span_singleton_mul_span_singleton,multiplicity_mul hp (.of_prime_left hp
    (mul_ne_zero (mt span_singleton_eq_bot.mp hx) (mt span_singleton_eq_bot.mp hy)))]

lemma ordHigh (P : Ideal (𝓞 K)) (hp : Prime P) (x y t q a : 𝓞 K)
    (ht : t ≠ 0) (he : x*y=t^5) (hc : IsCoprime q t)
    (hy : y=x^2-3*a*x+3*q)
    (h : ordI P 3 ≤ ordI P x) : 5 ∣ ordI P x + ordI P 3 := by
  have eq := ordSum P hp ht he
  have h0 : x*y ≠ 0 := he.symm ▸ pow_ne_zero 5 ht
  have hx := left_ne_zero_of_mul h0
  have hn := right_ne_zero_of_mul h0
  let n := ordI P 3
  by_cases hh : ordI P x=0
  · omega
  have xm : x ∈ P := by simpa using (memOrd P hp hx 1).mpr (by omega)
  have tm : t ∈ P := ((isPrime_of_prime hp).pow_mem_iff_mem 5 (by decide)).mp
    (by rw [← he];exact P.mul_mem_right _ xm)
  have hq : q ∉ P := by
    intro hq
    obtain ⟨u,v,hv⟩ := hc
    exact (isPrime_of_prime hp).ne_top ((Ideal.eq_top_iff_one P).mpr
      (hv ▸ P.add_mem (P.mul_mem_left u hq) (P.mul_mem_left v tm)))
  have qn : q ≠ 0 := by intro hz; exact hq (hz.symm ▸ P.zero_mem)
  have h3 : (3:𝓞 K) ≠ 0 := by norm_num
  have hq0 : ordI P q=0 := multiplicity_eq_zero_of_not_dvd (by
    rw [Ideal.dvd_iff_le,prI,span_singleton_le_iff_mem];exact hq)
  have ho : ordI P (3*q) = n := by rw [ordAdd P hp h3 qn,hq0,add_zero]
  have hx' := (memOrd P hp hx n).mpr h
  have h3' := (memOrd P hp h3 n).mpr le_rfl
  have hh' : x^2-3*a*x ∈ P^(n+1) := by
    rw [pow_succ,sq]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul hx' xm) (Ideal.mul_mem_mul ((P^n).mul_mem_right a h3') xm)
  have hy0 : y ∈ P^n := by
    rw [hy]
    exact (P^n).add_mem ((Ideal.pow_le_pow_right (by omega : n ≤ n+1)) hh')
      ((memOrd P hp (mul_ne_zero h3 qn) n).mpr ho.ge)
  have hy1 : y ∉ P^(n+1) := by
    intro hm
    rw [hy] at hm
    have hv := (P^(n+1)).sub_mem hm hh'
    rw [add_sub_cancel_left] at hv
    have hl := (memOrd P hp (mul_ne_zero h3 qn) _).mp hv
    omega
  rw [memOrd P hp hn] at hy0 hy1
  change 5 ∣ ordI P x + n
  omega
end Cb
namespace Cb
open Ideal
variable {e f : G} {K : Type} [Field K] [NumberField K]

structure Legit (A W : Cb e f) (t : G) : Prop where
  nz : t ≠ 0
  norm : nm W=t^5
  prime : IsCoprime (quad W) t
  loc : ∀ (I : Ideal (Cb e f)), 3 ∈ I → (W ∈ I ↔ A ∈ I)

lemma locFrom {A W D : Cb e f} (hd : IsCoprime (nm D) 3)
    (h : 3 ∣ W - A*D) : ∀ I : Ideal (Cb e f), 3 ∈ I → (W ∈ I ↔ A ∈ I) := by
  intro I h3
  have ht := I.mem_of_dvd h h3
  constructor
  · intro hw
    have ha : A*D ∈ I := by simpa using I.sub_mem hw ht
    obtain ⟨u,v,hv⟩ := hd.map (base e f)
    rw [map_ofNat,← adj_id] at hv
    have hc : A = (A*D)*(adj D*u)+3*(v*A) := by linear_combination -A*hv
    rw [hc]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ h3)
  · intro ha
    simpa using I.add_mem ht (I.mul_mem_right D ha)

lemma locOne {W : Cb e f} (hd : IsCoprime (nm W) 3) :
    ∀ I : Ideal (Cb e f), 3 ∈ I → (W ∈ I ↔ (1 : Cb e f) ∈ I) :=
  locFrom hd (by simp)

variable (φ : Cb e f →+* 𝓞 K) (S : Setup φ)
include S

lemma idNorm {A W : Cb e f} {t : G} (h : Legit A W t) :
    φ (base e f t) ≠ 0 ∧ φ W * φ (adj W) = φ (base e f t)^5 := by
  refine ⟨(map_ne_zero_iff _ S.inj).mpr (fun he => h.nz (congrArg Cb.x he)),?_⟩
  rw [← map_mul,adj_id,h.norm,map_pow,map_pow]

lemma high {A W : Cb e f} {t : G} (h : Legit A W t)
    (P : Ideal (𝓞 K)) (hp : Prime P) (hi : ordI P 3 ≤ ordI P (φ W)) :
    5 ∣ ordI P (φ W) + ordI P 3 := by
  obtain ⟨ht,he⟩ := idNorm φ S h
  apply ordHigh P hp _ _ _ (φ (base e f (quad W))) (φ (base e f W.x)) ht he
    ((h.prime.map (base e f)).map φ) _ hi
  rw [adjQuad,map_add,map_sub,map_pow,map_mul,map_mul (base e f),map_mul (base e f) 3,
    map_mul,map_mul,map_ofNat,map_ofNat]

omit S in
open scoped nonZeroDivisors in
open scoped nonZeroDivisors in
lemma mkTest (J : (Ideal (𝓞 K))⁰) : ClassGroup.mk0 J = 1 ↔ (J : Ideal (𝓞 K)).IsPrincipal :=
  ClassGroup.mk0_eq_one_iff J.property
omit S in
open scoped nonZeroDivisors in
set_option maxHeartbeats 550000 in
lemma pads (K : Type) [Field K] [NumberField K] :
    ∃ r : Kernel5 K → 𝓞 K, (∀ k, r k ≠ 0) ∧ ∀ (a : 𝓞 K), a ≠ 0 →
      ∀ I : Ideal (𝓞 K), I^5 = prI a →
      ∃ (k : Kernel5 K) (x : 𝓞 K), Associated (x^5) (a*r k) := by
  classical
  have gen (k : Kernel5 K) : ∃ (b : 𝓞 K) (J : (Ideal (𝓞 K))⁰),
      ClassGroup.mk0 J = k.val⁻¹ ∧ prI b = (J : Ideal (𝓞 K))^5 := by
    obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective k.val⁻¹
    have h : ClassGroup.mk0 (J^5)=1 := by
      rw [map_pow,hJ,inv_pow,show k.val^5=1 from k.property,inv_one]
    have h0 := (mkTest (J^5)).mp h
    rw [SubmonoidClass.coe_pow] at h0
    obtain ⟨b,hb⟩ := h0
    change (J:Ideal (𝓞 K))^5=span {b} at hb
    exact ⟨b,J,hJ,hb.symm⟩
  choose r J he hr using gen
  refine ⟨r,?_,?_⟩
  · intro k
    exact mt span_singleton_eq_bot.mpr (by
      change prI (r k) ≠ 0
      rw [hr]
      exact pow_ne_zero _ (mem_nonZeroDivisors_iff_ne_zero.mp (J k).property))
  intro a ha I hI
  have nz : I ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide : 5 ≠ 0)] at hI
    exact ha (span_singleton_eq_bot.mp hI.symm)
  let U : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero nz⟩
  have hv : ClassGroup.mk0 U ^ 5 = 1 := by
    rw [← map_pow]
    apply (mkTest (U^5)).mpr
    rw [SubmonoidClass.coe_pow]
    exact ⟨a,hI⟩
  let k : Kernel5 K := ⟨ClassGroup.mk0 U,hv⟩
  have h : ClassGroup.mk0 (U*J k)=1 := by
    rw [map_mul,he];exact mul_inv_cancel _
  have h0 := (mkTest (U*J k)).mp h
  change (I*(J k:Ideal (𝓞 K))).IsPrincipal at h0
  obtain ⟨x,hx⟩ := h0
  change I*(J k:Ideal (𝓞 K))=span {x} at hx
  refine ⟨k,x,span_singleton_eq_span_singleton.mp ?_⟩
  rw [← span_singleton_pow,← hx,mul_pow,hI,← hr,prI,prI,span_singleton_mul_span_singleton]

set_option maxHeartbeats 600000 in
lemma principal (r : Kernel5 K → 𝓞 K)
    (hr : ∀ (a : 𝓞 K), a ≠ 0 → ∀ I : Ideal (𝓞 K), I^5 = prI a →
      ∃ (k : Kernel5 K) (x : 𝓞 K), Associated (x^5) (a*r k))
    {A W V : Cb e f} {t u : G} (h : Legit A W t) (h' : Legit A V u) :
    ∃ (i : Kernel5 K × (Fin (rank K) → Fin 5)) (y : 𝓞 K),
      φ W * (φ (adj V)*r i.1) = ↑(digitProd K i.2) * y^5 := by
  obtain ⟨ht,he⟩ := idNorm φ S h
  obtain ⟨hu,hf⟩ := idNorm φ S h'
  have hw : φ W * φ (adj W) ≠ 0 := he.symm ▸ pow_ne_zero 5 ht
  have hv : φ V * φ (adj V) ≠ 0 := hf.symm ▸ pow_ne_zero 5 hu
  have step : ∀ P : Ideal (𝓞 K), Prime P → 5 ∣ ordI P (φ W * φ (adj V)) := by
    intro P hp
    have hm (n : ℕ) (hn : n ≤ ordI P 3) :
        n ≤ ordI P (φ W) ↔ n ≤ ordI P (φ V) := by
      have h3 : 3 ∈ comap φ (P^n) := by
        rw [mem_comap,map_ofNat,memOrd P hp (by norm_num : (3:𝓞 K) ≠ 0)]
        exact hn
      rw [← memOrd P hp (left_ne_zero_of_mul hw),← memOrd P hp (left_ne_zero_of_mul hv)]
      exact (h.loc _ h3).trans (h'.loc _ h3).symm
    rw [ordAdd P hp (left_ne_zero_of_mul hw) (right_ne_zero_of_mul hv)]
    have ht' := ordSum P hp hu hf
    by_cases hh : ordI P 3 ≤ ordI P (φ W)
    · have ha := high φ S h P hp hh
      have hb := high φ S h' P hp ((hm _ le_rfl).mp hh)
      omega
    · have hv' := (hm _ le_rfl).not.mp hh
      have h1 := (hm _ (le_of_not_ge hh)).mp le_rfl
      have h2 := (hm _ (le_of_not_ge hv')).mpr le_rfl
      omega
  obtain ⟨I,hI⟩ := fifthByOrd _ step
  obtain ⟨k,x,u,hx⟩ := hr _ (mul_ne_zero (left_ne_zero_of_mul hw) (right_ne_zero_of_mul hv)) I hI
  obtain ⟨i,y,rfl⟩ := classCover S.tors u
  refine ⟨(k,i),x*y,?_⟩
  dsimp only
  rw [← mul_assoc,← hx,Units.val_mul,Units.val_pow_eq_pow_val]
  ring
end Cb
namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]
structure Rep (e f : G) where
  w : Cb e f
  t : G
  d : Cb e f
  inv : G
def picked (l : List (Rep e f)) (i : Fin (25*width f)) : Rep e f := l.getD i.val ⟨1,1,1,1⟩
def Arrives (A : Cb e f) (v : Rep e f) :=
  ∃ X : Cb e f, v.w*X^5 = base e f (3*v.t)^5*A

variable (φ : Cb e f →+* 𝓞 K) (S : Setup φ)
include S
set_option maxHeartbeats 150000 in
lemma collapse {A W D : Cb e f} {u : G} (v : Rep e f) (h : Legit A v.w v.t) (h' : Legit A D u)
    (i : Fin (rank K) → Fin 5) (m : 𝓞 K) (hm : m ≠ 0) (x y : 𝓞 K)
    (hx : φ W * (φ (adj D)*m) = ↑(digitProd K i) * x^5)
    (hy : φ v.w * (φ (adj D)*m) = ↑(digitProd K i) * y^5) :
    Arrives W v := by
  obtain ⟨V,t,d,r⟩ := v
  change Legit A V t at h
  change φ V * (φ (adj D)*m) = ↑(digitProd K i) * y^5 at hy
  unfold Arrives
  dsimp only
  obtain ⟨nt,et⟩ := idNorm φ S h
  obtain ⟨nu,eu⟩ := idNorm φ S h'
  have nv : φ V * φ (adj V) ≠ 0 := et.symm ▸ pow_ne_zero 5 nt
  have nd : φ D * φ (adj D) ≠ 0 := eu.symm ▸ pow_ne_zero 5 nu
  have ny : y ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide : 5 ≠ 0),mul_zero] at hy
    exact mul_ne_zero (left_ne_zero_of_mul nv) (mul_ne_zero (right_ne_zero_of_mul nd) hm) hy
  have H : φ V*x^5=φ W*y^5 := by
    apply mul_right_cancel₀ (mul_ne_zero (right_ne_zero_of_mul nd) hm)
    rw [mul_right_comm,hy,mul_right_comm (φ W),hx]
    ring
  have ht : (φ (base e f t)*x)^5=y^5*(φ W*φ (adj V)) := by
    rw [mul_pow,← et,mul_right_comm,H]
    ring
  obtain ⟨z,hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp
    (show y^5 ∣ (φ (base e f t)*x)^5 from ⟨_,ht⟩)
  rw [hz,mul_pow] at ht
  have he := mul_left_cancel₀ (pow_ne_zero 5 ny) ht
  obtain ⟨X,hX⟩ := S.index3 z
  refine ⟨X,S.inj ?_⟩
  rw [map_mul,map_pow,hX,mul_pow,he,map_mul,map_pow,map_mul (base _ _),map_mul,
    map_ofNat,map_ofNat,mul_pow,← et]
  ring

set_option maxHeartbeats 1200000 in
lemma matchRep {A W : Cb e f} {b : G} (h : Legit A W b) (l : List (Rep e f))
    (okL : ∀ i, Legit A (picked l i).w (picked l i).t)
    (sep : ∀ i j, Arrives (picked l i).w (picked l j) → i=j) :
    ∃ i, Arrives W (picked l i) := by
  classical
  obtain ⟨r,hr,hp⟩ := pads K
  let T := Kernel5 K × (Fin (rank K) → Fin 5)
  let _ : NeZero (25*width f) := ⟨by unfold width;split <;> decide⟩
  let _ : Fintype (Kernel5 K) := Fintype.ofFinite _
  choose s y hy using fun i => principal φ S r hp (okL i) (okL 0)
  have hi : Function.Injective s := by
    intro i j he
    have hh := hy i
    rw [he] at hh
    exact sep i j (collapse φ S (W:=(picked l i).w) (picked l j) (okL j) (okL 0)
      _ _ (hr (s j).1) (y i) (y j) hh (hy j))
  have card : Fintype.card T ≤ Fintype.card (Fin (25*width f)) := by
    dsimp only [T]
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      S.rank2,← Nat.card_eq_fintype_card]
    have := S.class5
    omega
  have sur := (Fintype.bijective_iff_injective_and_card s).mpr
    ⟨hi,le_antisymm (Fintype.card_le_of_injective _ hi) card⟩ |>.2
  obtain ⟨w,x,hx⟩ := principal φ S r hp h (okL 0)
  obtain ⟨i,rfl⟩ := sur w
  exact ⟨i,collapse φ S (W:=W) (picked l i) (okL i) (okL 0)
    _ _ (hr (s i).1) x (y i) hx (hy i)⟩
end Cb
structure Vec where
  x : G
  y : G
  z : G
  deriving DecidableEq

def dot (u v : Vec) : G := u.x*v.x + u.y*v.y + u.z*v.z
def det (u v w : Vec) : G :=
  u.x*(v.y*w.z-v.z*w.y) + u.y*(v.z*w.x-v.x*w.z) + u.z*(v.x*w.y-v.y*w.x)
def wt (v : Vec) : ℤ := v.x.norm + v.y.norm + v.z.norm
def small (B : ℤ) (v : Vec) : Prop :=
  v.x.norm ≤ B^2 ∧ v.y.norm ≤ B^2 ∧ v.z.norm ≤ B^2
def onLine (m : G) (b v : Vec) : Prop :=
  ∃ t : G, m ∣ v.x - b.x*t ∧ m ∣ v.y - b.y*t ∧ m ∣ v.z - b.z*t

lemma narrow {m r : G} (hd : m ∣ r) (hs : r.norm < m.norm) : r = 0 := by
  obtain ⟨s,rfl⟩ := hd
  by_cases h : s = 0
  · rw [h,mul_zero]
  have ht := GaussianInt.norm_le_norm_mul_left m h
  have hh := Int.ofNat_le.mpr ht
  rw [GaussianInt.abs_natCast_norm,GaussianInt.abs_natCast_norm] at hh
  exact (hs.not_ge hh).elim

lemma three (a b c : G) :
    (a+b+c).norm ≤ 3 * (a.norm + b.norm + c.norm) := by
  simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add]
  nlinarith only [sq_nonneg (a.re-b.re),sq_nonneg (a.re-c.re),sq_nonneg (b.re-c.re),
    sq_nonneg (a.im-b.im),sq_nonneg (a.im-c.im),sq_nonneg (b.im-c.im)]

lemma vanish {m : G} {B : ℤ} {b v : Vec} (u : Vec) (t : G) (hd : dot u b = m*t)
    (hs : 3*B^2*wt u < m.norm) (h : small B v) (hl : onLine m b v) : dot u v = 0 := by
  obtain ⟨s,hx,hy,hz⟩ := hl
  apply narrow (m := m)
  · have e : dot u v = u.x*(v.x-b.x*s) + u.y*(v.y-b.y*s) + u.z*(v.z-b.z*s) + dot u b*s := by
      unfold dot
      ring
    rw [e,hd]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
      (dvd_mul_of_dvd_right hz _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · refine lt_of_le_of_lt (three _ _ _) (lt_of_le_of_lt ?_ hs)
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_mul,Zsqrtd.norm_mul]
    unfold wt
    linarith only [mul_le_mul_of_nonneg_left h.1 (GaussianInt.norm_nonneg u.x),
      mul_le_mul_of_nonneg_left h.2.1 (GaussianInt.norm_nonneg u.y),
      mul_le_mul_of_nonneg_left h.2.2 (GaussianInt.norm_nonneg u.z)]

lemma trivialKernel (u v w X : Vec) (h : det u v w ≠ 0)
    (a : dot u X = 0) (b : dot v X = 0) (c : dot w X = 0) :
    X.x = 0 ∧ X.y = 0 ∧ X.z = 0 := by
  unfold dot at a b c
  refine ⟨(mul_eq_zero.mp (show det u v w * X.x = 0 from ?_)).resolve_left h,
    (mul_eq_zero.mp (show det u v w * X.y = 0 from ?_)).resolve_left h,
    (mul_eq_zero.mp (show det u v w * X.z = 0 from ?_)).resolve_left h⟩ <;> unfold det
  · linear_combination (v.y*w.z-v.z*w.y)*a + (w.y*u.z-w.z*u.y)*b + (u.y*v.z-u.z*v.y)*c
  · linear_combination (v.z*w.x-v.x*w.z)*a + (w.z*u.x-w.x*u.z)*b + (u.z*v.x-u.x*v.z)*c
  · linear_combination (v.x*w.y-v.y*w.x)*a + (w.x*u.y-w.y*u.x)*b + (u.x*v.y-u.y*v.x)*c

def excluded (m : G) (b : Vec) (B : ℤ) : Prop :=
  ∀ X, small B X → onLine m b X → X.y = 0 ∧ X.z = 0 ∧ (X.x = 0 ∨ b.y = 0)

lemma rule (m : G) (b : Vec) (B : ℤ) (u v w : Vec) (r s t : G)
    (h : det u v w ≠ 0 ∧
      dot u b = m*r ∧ 3*B^2*wt u < m.norm ∧
      dot v b = m*s ∧ 3*B^2*wt v < m.norm ∧
      dot w b = m*t ∧ 3*B^2*wt w < m.norm) : excluded m b B := by
  obtain ⟨hd,h1,h2,h3,h4,h5,h6⟩ := h
  intro X hX hL
  obtain ⟨a,c,d⟩ := trivialKernel u v w X hd (vanish u r h1 h2 hX hL)
    (vanish v s h3 h4 hX hL) (vanish w t h5 h6 hX hL)
  exact ⟨c,d,.inl a⟩

lemma scalarRule (m : G) (B : ℤ) (h : B^2 < m.norm) : excluded m ⟨1,0,0⟩ B := by
  rintro X hX ⟨s,_,hy,hz⟩
  simp only [zero_mul, sub_zero] at hy hz
  exact ⟨narrow hy (lt_of_le_of_lt hX.2.1 h),narrow hz (lt_of_le_of_lt hX.2.2 h),.inr rfl⟩
namespace Cb
section LiftPrime
variable {R : Type} [CommRing R] {e f : R}

lemma increase {S : Type} [CommRing S] {p : ℕ} (hp : p.Prime)
    (t : S) (ht : t ∣ (p:S)) (x y : S) (h : t ∣ x-y) (n : ℕ) :
    t^(n+1) ∣ x^(p^n) - y^(p^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ p n,pow_mul,pow_mul]
    obtain ⟨w,hw⟩ := ih
    have hxy := eq_add_of_sub_eq hw
    let a := t^(n+1)*w
    let b := y^(p^n)
    obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hp a b
    rw [hxy]
    change t^(n+1+1) ∣ (a+b)^p-b^p
    rw [hr,add_right_comm (a^p) (b^p),add_sub_cancel_right]
    apply dvd_add
    · unfold a
      rw [mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow t (by nlinarith [hp.two_le])) _
    · rw [pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (mul_dvd_mul ht (dvd_mul_right _ _)) _) _

lemma reduceAdd {S : Type} [CommRing S] {p : ℕ} (hp : p.Prime)
    {t : S} (ht : t ∣ (p:S)) (a b : S) : t ∣ (a+b)^p - (a^p+b^p) := by
  obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hp a b
  rw [hr,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _) _

lemma ramPower (X : Cb e f) {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    {t : R} (ht : t ∣ (p:R)) (hd : t ∣ e*f) :
    base e f t ∣ X^p - base e f X.x ^ p := by
  let u : Cb e f := ⟨0,1,0⟩
  let v : Cb e f := ⟨0,0,1⟩
  let B := base e f
  have ht' : B t ∣ (p : Cb e f) := by simpa using map_dvd B ht
  have part (Y : Cb e f) (x : R) (hy : t ∣ x) (h : Y^3=B x) (z : R) :
      B t ∣ (B z * Y)^p := by
    rw [mul_pow]
    apply dvd_mul_of_dvd_right
    exact dvd_trans (by rw [h]; exact map_dvd B hy : B t ∣ Y^3) (pow_dvd_pow _ h3)
  have hu := part u _ (show t ∣ e*f^2 by rw [sq,← mul_assoc]; exact dvd_mul_of_dvd_left hd _) (cubeU e f) X.y
  have hv := part v _ (show t ∣ f*e^2 by rw [sq,← mul_assoc,mul_comm f e]; exact dvd_mul_of_dvd_left hd _) (cubeV e f) X.z
  have decomp : X = B X.x + B X.y*u + B X.z*v := by
    change X = (⟨X.x,0,0⟩ : Cb e f) + ⟨X.y,0,0⟩ * u + ⟨X.z,0,0⟩ * v
    apply Cb.eq <;> simp [u,v,times,plus]
  have H := dvd_add (reduceAdd hp ht' (B X.x+B X.y*u) (B X.z*v))
    (dvd_add (reduceAdd hp ht' (B X.x) (B X.y*u)) (dvd_add hu hv))
  conv => rhs; lhs; lhs; rw [decomp]
  convert H using 1
  unfold B
  ring

lemma scalarLift {p n j : ℕ} (hp : p.Prime) (hn : p^n = 5*j+1)
    {t : R} (ht : t ∣ (p:R)) (hz : t^(n+1)=0)
    (X : Cb e f) (a b : R) (hb : IsUnit b)
    (h : base e f t ∣ X - base e f a) (h5 : X^5 = base e f b) :
    ∃ z, X = base e f z := by
  let B := base e f
  have ht' : B t ∣ (p : Cb e f) := by simpa using map_dvd B ht
  have h' := increase hp _ ht' _ _ h n
  rw [← map_pow,hz,map_zero,zero_dvd_iff,sub_eq_zero,hn,pow_succ,pow_mul,h5] at h'
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp (hb.pow j)
  refine ⟨s * a^(5*j+1),?_⟩
  rw [map_mul,map_pow,← h',← mul_assoc,← map_pow,← map_mul,mul_comm s,hs,map_one,one_mul]
end LiftPrime
end Cb
namespace Cb

lemma fifthRam (e f : F) (h : e*f = 0) (X : Cb e f) :
    X^5 = base e f X.x := by
  have z : (5 : Cb e f) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (base e f) (by decide : (5 : F)=0)
  have add (a b : Cb e f) : (a+b)^5 = a^5 + b^5 := by
    rw [binom,z,zero_mul,add_zero]
  let u : Cb e f := ⟨0,1,0⟩
  let v : Cb e f := ⟨0,0,1⟩
  have decomp : X = base e f X.x + base e f X.y * u + base e f X.z * v := by
    change X = (⟨X.x,0,0⟩ : Cb e f) + ⟨X.y,0,0⟩ * u + ⟨X.z,0,0⟩ * v
    apply Cb.eq <;> simp [u,v,times,plus]
  have hu : u^5 = 0 := by
    rw [show u^5=u^3*u^2 from pow_add u 3 2,cubeU,sq,← mul_assoc,h,zero_mul,map_zero,zero_mul]
  have hv : v^5 = 0 := by
    rw [show v^5=v^3*v^2 from pow_add v 3 2,cubeV,sq,← mul_assoc,mul_comm f e,h,
      zero_mul,map_zero,zero_mul]
  conv => lhs; rw [decomp,add,add,mul_pow,mul_pow,hu,hv]
  simp [← map_pow, (by decide : ∀ a : F, a^5=a)]

lemma ramTest {e f : M} (V Y : Cb e f) (a : M) (ha : IsUnit a)
    (eqn : base e f a = V*Y^5) (h : red e * red f = 0) :
    (V^5).y = 0 ∧ (V^5).z = 0 := by
  have hs : (Y^5)^5 = base e f (Y.x^5) := by
    rw [map_pow]
    apply fifthEq
    rw [map_pow,fifthRam _ _ h]
    change (⟨red Y.x,0,0⟩ : Cb (red e) (red f)) = ⟨red Y.x,red 0,red 0⟩
    rw [map_zero]
  have hm := congrArg (fun x => x^5) eqn
  change (base e f a)^5 = (V*Y^5)^5 at hm
  rw [mul_pow,hs,← map_pow] at hm
  have he : (⟨a^5,0,0⟩ : Cb e f) = V^5 * ⟨Y.x^5,0,0⟩ := hm
  have hx := congrArg Cb.x he
  have hy := congrArg Cb.y he
  have hz := congrArg Cb.z he
  simp only [times,mul_zero,add_zero,zero_add] at hx hy hz
  have hu := isUnit_of_mul_isUnit_right (hx ▸ ha.pow 5 : IsUnit ((V^5).x * Y.x^5))
  exact ⟨hu.mul_left_inj.mp (by rw [zero_mul]; exact hy.symm),
    hu.mul_left_inj.mp (by rw [zero_mul]; exact hz.symm)⟩

def subst (i : M) (hi : i*i = -1) : G →+* M :=
  Zsqrtd.lift (d := -1) ⟨i,by rw [hi,Int.cast_neg,Int.cast_one]⟩
def left : G →+* M := subst 7 (by decide)
def right : G →+* M := subst 18 (by decide)

def choices : List M := [0,1,7,18,24]
lemma fifthChoices : ∀ x : M, x^5 ∈ choices := by decide

lemma reduce5 (φ : G →+* M) (a b c : G) (he : a^3 + b^5 = c^17) :
    φ c ^ 17 - φ a ^ 3 ∈ choices := by
  have h := congrArg φ he
  rw [map_add,map_pow,map_pow,map_pow] at h
  rw [← h,add_sub_cancel_left]
  exact fifthChoices _
end Cb
namespace Cb

variable {R : Type} [CommRing R] {e f : R}
def good (e f : R) : Prop :=
  ∀ (X : Cb e f) (b : R), IsUnit b → X^5 = base e f b → ∃ z, X = base e f z

lemma compare (H : good e f) (X Y V : Cb e f) (a b : R)
    (ha : IsUnit a) (hb : IsUnit b)
    (h : V*X^5 = base e f a) (h' : V*Y^5 = base e f b) :
    ∃ z, X = Y * base e f z := by
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp hb
  let B := base e f
  let W := V * Y^4 * B s
  have hw : Y*W = 1 := by
    calc
      _ = V*Y^5*B s := by unfold W; ring
      _ = 1 := by rw [h',← map_mul,hs,map_one]
  have eq : (X*W)^5 = B (a*s) := by
    have v : V*B s = W^5 := by
      calc
        _ = V * B s * (Y*W)^5 := by rw [hw,one_pow,mul_one]
        _ = V*Y^5*B s*W^5 := by ring
        _ = _ := by rw [h',← map_mul,hs,map_one,one_mul]
    rw [mul_pow,← v,← mul_assoc,mul_comm (X^5),h,map_mul]
  obtain ⟨z,hz⟩ := H _ _ (ha.mul (isUnit_iff_exists_inv.mpr ⟨b,(mul_comm _ _).trans hs⟩)) eq
  exact ⟨z,by rw [← hz, mul_left_comm, hw,mul_one]⟩

lemma oddGood {p n j : ℕ} (hp : p.Prime) (hp' : 3 ≤ p) (hn : p^(n+1)=5*j+1)
    {t : R} (ht : t ∣ (p:R)) (hz : t^(n+1)=0) (hd : t ∣ e*f) : good e f := by
  intro X b hb h5
  let B := base e f
  have ht' : B t ∣ (p : Cb e f) := by simpa using map_dvd B ht
  have h' := increase hp _ ht' _ _ (ramPower X hp hp' ht hd) n
  rw [← map_pow,hz,map_zero,zero_dvd_iff,sub_eq_zero,← pow_mul,← pow_mul,
    ← pow_succ',hn,pow_succ,(show X^(5*j)=(X^5)^j from pow_mul _ _ _),h5] at h'
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp (hb.pow j)
  refine ⟨s * X.x^(5*j+1),?_⟩
  rw [map_mul,map_pow,← h',← mul_assoc,← map_pow,← map_mul,mul_comm s,hs,map_one,one_mul]

def pi : G := ⟨1,1⟩
def parity : G →+* ZMod 2 := Zsqrtd.lift (d := -1) ⟨1, by decide⟩

lemma parityZero (x : G) : parity x = 0 ↔ pi ∣ x := by
  have h : parity x = ((x.re + x.im : ℤ) : ZMod 2) := by
    change (x.re : ZMod 2) + x.im*1 = _
    rw [mul_one,Int.cast_add]
  constructor
  · intro hx
    rw [h,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨a,ha⟩ := hx
    refine ⟨⟨a,x.im-a⟩,?_⟩
    apply Zsqrtd.ext <;> simp [pi]; omega
  · rintro ⟨y,rfl⟩
    rw [map_mul,show parity pi = 0 by decide,zero_mul]

abbrev Q (m : G) := G ⧸ Ideal.span ({m} : Set G)
def proj (m : G) : G →+* Q m := Ideal.Quotient.mk _
lemma pzero (m x : G) : proj m x = 0 ↔ m ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma punit {m x : G} (h : IsCoprime x m) : IsUnit (proj m x) := by
  have ht := h.map (proj m)
  rw [(pzero m m).mpr dvd_rfl,isCoprime_zero_right] at ht
  exact ht

lemma evenGood {m : G} (hm : pi ∣ m) (hz : m ∣ pi^41) (e f : Q m) : good e f := by
  intro X b hb h5
  let r : Q m →+* ZMod 2 := Ideal.Quotient.lift _ parity (by
    intro x hx
    exact (parityZero x).mpr (hm.trans (Ideal.mem_span_singleton.mp hx)))
  have ker (x : Q m) (hx : r x = 0) : proj m pi ∣ x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact map_dvd (proj m) ((parityZero y).mp hx)
  have step : ∀ d g x y z : ZMod 2, (⟨x,y,z⟩ : Cb d g)^5=1 → y=0 ∧ z=0 := by decide
  have he := congrArg (lift e f r) h5
  rw [map_pow] at he
  have he' : (⟨r X.x,r X.y,r X.z⟩ : Cb (r e) (r f))^5=1 := by
    have h1 : r b = 1 := (by decide : ∀ w : ZMod 2, w ≠ 0 → w=1) _ (hb.map r).ne_zero
    change (lift e f r X)^5=1
    rw [he]
    change (⟨r b,r 0,r 0⟩ : Cb (r e) (r f))=1
    rw [h1,map_zero]; rfl
  obtain ⟨hy,hz'⟩ := step _ _ _ _ _ he'
  obtain ⟨u,hu⟩ := ker _ hy
  obtain ⟨v,hv⟩ := ker _ hz'
  apply scalarLift (n:=40) (j:=219902325555) Nat.prime_two (by decide)
    (t:=proj m pi) (by simpa only [map_ofNat,Nat.cast_ofNat] using map_dvd (proj m) (show pi ∣ (2:G) from
      ⟨⟨1,-1⟩,by decide⟩)) (by rw [← map_pow];exact (pzero _ _).mpr hz) X X.x b hb _ h5
  refine ⟨⟨0,u,v⟩,?_⟩
  change X - (⟨X.x,0,0⟩ : Cb e f) = (⟨proj m pi,0,0⟩ : Cb e f)*⟨0,u,v⟩
  apply Cb.eq <;> simp [sub_eq_add_neg,opp,plus,times,hu,hv]

end Cb
namespace Cb

section
variable {R S : Type} [CommRing R] [CommRing S] {e f : R}
lemma liftBase (φ : R →+* S) (x : R) :
    lift e f φ (base e f x) = base (φ e) (φ f) (φ x) := by
  change (⟨φ x,φ 0,φ 0⟩ : Cb (φ e) (φ f)) = ⟨φ x,0,0⟩
  rw [map_zero]

lemma down (φ : R →+* S) (hg : good (φ e) (φ f))
    (X : Cb e f) (a : R) (ha : IsUnit a) (he : X^5 = base e f a) :
    φ X.y = 0 ∧ φ X.z = 0 := by
  have hl := congrArg (lift e f φ) he
  rw [map_pow,liftBase] at hl
  obtain ⟨z,hz⟩ := hg _ _ (ha.map φ) hl
  exact ⟨congrArg Cb.y hz,congrArg Cb.z hz⟩
end

variable {m r s e f : G}
def ok (m e f : G) := good (proj m e) (proj m f)

lemma combine (hm : m=r*s) (hrs : IsCoprime r s) (hr : ok r e f) (hs : ok s e f) :
    ok m e f := by
  intro X a ha he
  have aux (d : G) (hd : d ∣ m) (h : ok d e f) :
      ∀ y : G, proj m y = X.y ∨ proj m y = X.z → d ∣ y := by
    let φ : Q m →+* Q d := Ideal.Quotient.lift _ (proj d) (by
      intro y hy
      exact (pzero _ _).mpr (hd.trans (Ideal.mem_span_singleton.mp hy)))
    have hf : good (φ (proj m e)) (φ (proj m f)) := h
    obtain ⟨hy,hz⟩ := down φ hf X a ha he
    intro y h'
    apply (pzero _ _).mp
    change φ (proj m y) = 0
    rcases h' with h'|h'
    · rwa [h']
    · rwa [h']
  have elim (x : Q m) (hx : x=X.y ∨ x=X.z) : x=0 := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (pzero _ _).mpr
    have h1 := aux r (by rw [hm]; exact dvd_mul_right _ _) hr y hx
    have h2 := aux s (by rw [hm]; exact dvd_mul_left _ _) hs y hx
    rw [hm]
    exact hrs.mul_dvd h1 h2
  exact ⟨X.x,Cb.eq rfl (elim _ (.inl rfl)) (elim _ (.inr rfl))⟩

lemma oddOk {p n j : ℕ} (hp : p.Prime) (hp' : 3 ≤ p) (hn : p^(n+1)=5*j+1)
    (t : G) (ht : t ∣ (p:G)) (hz : m ∣ t^(n+1)) (hd : t ∣ e*f) : ok m e f := by
  apply oddGood hp hp' hn (t:=proj m t)
  · rw [← map_natCast (proj m)]
    exact map_dvd _ ht
  · rw [← map_pow]
    exact (pzero _ _).mpr hz
  · rw [← map_mul]
    exact map_dvd _ hd

def asVec (X : Cb e f) : Vec := ⟨X.x,X.y,X.z⟩

lemma getLine (H : ok m e f) (X Y V : Cb e f) (a b : G)
    (ha : IsCoprime a m) (hb : IsCoprime b m)
    (h : lift e f (proj m) (V*X^5) = base _ _ (proj m a))
    (h' : lift e f (proj m) (V*Y^5) = base _ _ (proj m b)) :
    onLine m (asVec Y) (asVec X) := by
  rw [map_mul,map_pow] at h h'
  obtain ⟨z,hz⟩ := compare H _ _ _ _ _ (punit ha) (punit hb) h h'
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
  change (⟨proj m X.x,proj m X.y,proj m X.z⟩ : Cb (proj m e) (proj m f)) =
    ⟨proj m Y.x,proj m Y.y,proj m Y.z⟩ * ⟨proj m t,0,0⟩ at hz
  have hx := congrArg Cb.x hz
  have hy := congrArg Cb.y hz
  have hw := congrArg Cb.z hz
  simp only [times,mul_zero,add_zero,zero_add] at hx hy hw
  refine ⟨t,?_⟩
  simp only [asVec,← pzero,map_sub,map_mul,hx,hy,hw,sub_self,and_self]

end Cb
namespace Cb

def obj {R : Type} [CommRing R] (e f a k : R) : Cb e f := ⟨a,-k,0⟩
variable {e f : G}

def quick {S : Type} [CommMonoid S] (a : S) : S :=
  let b := a*a
  b*b*a

lemma quickPow {S : Type} [CommMonoid S] (a : S) : quick a = a^5 := by
  unfold quick
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

def test (φ : G →+* M) (c k : G) (V : Cb e f) : Bool :=
  let v := lift e f φ V
  let z := quick v
  if red (φ e) * red (φ f) = 0 then decide (z.y = 0 ∧ z.z = 0)
  else (List.finRange 25).any fun a =>
    let x : M := a
    let A := obj (φ e) (φ f) x (φ k)
    decide (red (φ c) ≠ 0 ∨ red x ≠ 0) && decide (φ c ^ 17 - x ^ 3 ∈ choices) &&
      decide (quick (quick A) * v = quick z * A)

lemma passes (φ : G →+* M) (a b c k : G) (V : Cb e f) (Y : Cb (φ e) (φ f))
    (hac : IsCoprime a c) (he : a^3+b^5=c^17)
    (eqn : obj (φ e) (φ f) (φ a) (φ k) = lift e f φ V * Y^5)
    (hr : red (φ e) * red (φ f) = 0 → φ k = 0 ∧ IsUnit (φ a)) :
    test φ c k V = true := by
  simp only [test,quickPow]
  split
  next h =>
    obtain ⟨hk,ha⟩ := hr h
    rw [hk] at eqn
    simp only [obj,neg_zero] at eqn
    exact decide_eq_true (ramTest _ _ _ ha eqn h)
  next h =>
    have H := localTest _ _ _ eqn h
    apply List.any_eq_true.mpr
    refine ⟨(φ a : Fin 25),List.mem_finRange _,?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,decide_eq_true (reduce5 φ a b c he)⟩,decide_eq_true ?_⟩
    · by_cases h0 : red (φ c) = 0
      · have hh := (hac.map φ).map red
        rw [h0,isCoprime_zero_right] at hh
        refine .inr ?_
        obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hh
        intro hz
        rw [hz,zero_mul] at hw
        exact (by decide : (0:F) ≠ 1) hw
      exact .inl h0
    rw [← pow_mul, ← pow_mul]
    exact H

end Cb
namespace Cb

variable {e f : G}
def ready (φ : G →+* M) (c k d e f : G) : Prop :=
  red (φ d) ≠ 0 ∧ (red (φ e)*red (φ f) = 0 → φ k=0 ∧ red (φ c) = 0)

lemma redunit (z : M) (h : red z ≠ 0) : IsUnit z :=
  isUnit_iff_exists_inv.mpr ((by decide : ∀ x : M, red x ≠ 0 → ∃ y, x*y=1) z h)

lemma select (φ : G →+* M) (a b c k d : G) (V X : Cb e f)
    (h : ready φ c k d e f) (ha : IsCoprime a c) (he : a^3+b^5=c^17)
    (hf : V*X^5 = base e f d^5 * obj e f a k) : test φ c k V = true := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp (redunit _ h.1)
  let F := lift e f φ
  let B := base (φ e) (φ f)
  apply passes φ a b c k V (F X * B y) ha he
  · have hh := congrArg F hf
    rw [map_mul,map_pow,map_mul,map_pow,liftBase] at hh
    have key : F (obj e f a k) = obj (φ e) (φ f) (φ a) (φ k) := by
      change (⟨φ a,φ (-k),φ 0⟩ : Cb (φ e) (φ f)) = ⟨φ a,-φ k,0⟩
      rw [map_neg,map_zero]
    rw [key] at hh
    change F V * F X^5 = B (φ d)^5 * obj (φ e) (φ f) (φ a) (φ k) at hh
    change _ = F V * (F X * B y)^5
    rw [mul_pow,← mul_assoc,hh,mul_right_comm,← mul_pow,← map_mul,hy,map_one,one_pow,one_mul]
  · intro h0
    obtain ⟨hk,hc⟩ := h.2 h0
    have ht := (ha.map φ).map red
    rw [hc,isCoprime_zero_right] at ht
    refine ⟨hk,redunit _ ?_⟩
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp ht
    intro hzero
    rw [hzero,zero_mul] at hw
    exact (by decide : (0 : ZMod 5) ≠ 1) hw

end Cb
lemma height (a b c : G) (hb : b.norm.natAbs ≤ 25409468479949090007)
    (hc : c.norm.natAbs ≤ 8362) (he : a^3+b^5=c^17) :
    ‖(a : ℂ)‖ < 14900000000000000 ∧ ‖(c : ℂ)‖^17 < (10:ℝ)^34 := by
  have cast (x : G) : ‖(x : ℂ)‖^2 = (x.norm.natAbs : ℝ) := by
    rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm,
      Complex.normSq_eq_norm_sq]
  have hb' : ‖(b : ℂ)‖^5 < (329*10^46:ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, cast]
    exact_mod_cast (show b.norm.natAbs ^ 5 < (329*10^46 : ℕ)^2 from
      lt_of_le_of_lt (Nat.pow_le_pow_left hb 5) (by decide))
  have hc' : ‖(c : ℂ)‖^17 < (10:ℝ)^34 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [← pow_mul, Nat.mul_comm, pow_mul, cast]
    exact_mod_cast (show c.norm.natAbs ^ 17 < (10^34 : ℕ)^2 from
      lt_of_le_of_lt (Nat.pow_le_pow_left hc 17) (by decide))
  refine ⟨?_,hc'⟩
  have e := congrArg GaussianInt.toComplex (eq_sub_of_add_eq he)
  rw [map_pow,map_sub,map_pow,map_pow] at e
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  rw [← norm_pow, e]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [norm_pow,norm_pow]
  linarith only [hb',hc']

def val (X : Vec) (u v : ℂ) : ℂ := (X.x : ℂ) + X.y * u + X.z * v

lemma average (a b c d : ℂ) (B : ℝ) (ha : ‖a‖ < B) (hb : ‖b‖ < B)
    (hc : ‖c‖ < B) (hd : a+b+c=3*d) : ‖d‖ < B := by
  have h : ‖a+b+c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [hd,norm_mul] at h
  norm_num at h
  linarith only [h,ha,hb,hc]

lemma fourier (X : Vec) (u v r : ℂ) (B : ℤ) (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖)
    (hr : r^2+r+1=0) (hr' : ‖r‖=1)
    (h0 : ‖val X u v‖ < B) (h1 : ‖val X (r*u) (r^2*v)‖ < B)
    (h2 : ‖val X (r^2*u) (r*v)‖ < B) : small B X := by
  let a := val X u v
  let b := val X (r*u) (r^2*v)
  let c := val X (r^2*u) (r*v)
  have hb : ∀ n : ℕ, ‖r^n*b‖ < B := by
    intro n
    rw [norm_mul,norm_pow,hr',one_pow,one_mul]
    exact h1
  have hc : ∀ n : ℕ, ‖r^n*c‖ < B := by
    intro n
    rw [norm_mul,norm_pow,hr',one_pow,one_mul]
    exact h2
  have pass (x : G) (w : ℂ) (hw : 1 ≤ ‖w‖) (h : ‖(x : ℂ)*w‖ < B) : x.norm ≤ B^2 := by
    rw [norm_mul] at h
    have hl := lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) hw) h
    have he : (x.norm : ℝ) ≤ (B : ℝ)^2 := by
      rw [GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hl.le 2
    exact_mod_cast he
  refine ⟨pass _ 1 (by simp) ?_,pass _ u hu ?_,pass _ v hv ?_⟩
  · apply average _ _ _ _ _ h0 h1 h2
    unfold val
    linear_combination ((X.y:ℂ)*u+(X.z:ℂ)*v)*hr
  · apply average _ _ _ _ _ h0 (hb 2) (hc 1)
    dsimp [b,c,val]
    linear_combination ((X.x:ℂ) + 2*(X.y:ℂ)*u*(r-1) + (X.z:ℂ)*v*(r^2-r+1))*hr
  · apply average _ _ _ _ _ h0 (hb 1) (hc 2)
    dsimp [b,c,val]
    linear_combination ((X.x:ℂ) + 2*(X.z:ℂ)*v*(r-1) + (X.y:ℂ)*u*(r^2-r+1))*hr
namespace Cb
variable {e f : G}
lemma sqG (z : G) : ‖(z:ℂ)‖^2 = (z.norm : ℝ) := by
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]

lemma rootBound {B : ℤ} (hB : 0 ≤ B) {z : ℂ} {g : G} (h : z^3 = (g:ℂ))
    (hg : 1 ≤ g.norm ∧ g.norm ≤ B^6) : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ (B : ℝ) := by
  have eq : ‖z‖^6=(g.norm:ℝ) := by
    rw [show 6=3*2 by decide,pow_mul,← norm_pow,h,sqG]
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (norm_nonneg z)
    rw [eq,one_pow]
    exact_mod_cast hg.1
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by exact_mod_cast hB)
    rw [eq]
    exact_mod_cast hg.2

def weight (x : Cb e f) : ℤ := 3*(x.x.norm + 441*x.y.norm + 25*x.z.norm)
lemma wtBound (X : Cb e f) {u v : ℂ} (h : ‖u‖ ≤ 21) (g : ‖v‖ ≤ 5) :
    ‖val (asVec X) u v‖^2 ≤ (weight X : ℝ) := by
  let x := (X.x : ℂ)
  let y := (X.y : ℂ)
  let z := (X.z : ℂ)
  have a : ‖x+y*u+z*v‖ ≤ ‖x‖+‖y‖*21+‖z‖*5 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (le_refl _) ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left g (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  unfold weight
  push_cast
  rw [← sqG,← sqG,← sqG]
  dsimp [x,y,z]
  nlinarith only [sq_nonneg (‖(X.x:ℂ)‖-21*‖(X.y:ℂ)‖),
    sq_nonneg (‖(X.x:ℂ)‖-5*‖(X.z:ℂ)‖),sq_nonneg (21*‖(X.y:ℂ)‖-5*‖(X.z:ℂ)‖)]

def fit (V : Cb e f) (d : G) (B : ℤ) :=
  0 < B ∧ d.norm^5 * 15000000000000000^2 * weight (adj V) < (nm V).norm * B^10

lemma natAbsBound (d z : G) (x y w : ℂ) (H : (z:ℂ)*x^5=(d:ℂ)^5*y*w) :
    (z.norm:ℝ) * ‖x‖^10 = (d.norm:ℝ)^5 * ‖y‖^2 * ‖w‖^2 := by
  have q := congrArg (fun a : ℂ => ‖a‖^2) H
  simp only [norm_mul,norm_pow,mul_pow] at q
  rw [← sqG,← sqG,(show ‖x‖^10=(‖x‖^5)^2 from pow_mul _ 5 2),
    ← pow_mul (‖(d:ℂ)‖),Nat.mul_comm 2 5,pow_mul (‖(d:ℂ)‖)]
  exact q

set_option maxHeartbeats 500000 in
lemma boundEval (X V : Cb e f) (a k d : G) (B : ℤ)
    (he : V*X^5 = base e f d^5 * obj e f a k) (h : fit V d B)
    (u v : ℂ) (hu : ‖u‖ ≤ 21) (hv : ‖v‖ ≤ 5)
    (h1 : u*u=(f:ℂ)*v) (h2 : u*v=(e:ℂ)*f) (h3 : v*v=(e:ℂ)*u)
    (ha : ‖(a:ℂ)‖ < 14900000000000000) (hk : ‖(k:ℂ)‖ < 40000000000) :
    ‖val (asVec X) u v‖ < (B : ℝ) := by
  let F := evalAt (e:=e) (f:=f) GaussianInt.toComplex u v h1 h2 h3
  have H : base e f (nm V)*X^5 = base e f d^5 * obj e f a k * adj V := by
    rw [← he,← adj_id]
    ring
  have q := congrArg F H
  have sc (x : G) : F (base e f x) = (x : ℂ) := by
    change (x:ℂ) + GaussianInt.toComplex 0 * u + GaussianInt.toComplex 0*v = _
    simp
  rw [map_mul,sc,map_pow,map_mul,map_mul,map_pow,sc] at q
  have q' := natAbsBound d (nm V) (F X) (F (obj e f a k)) (F (adj V)) q
  have ho : ‖F (obj e f a k)‖ ≤ 15000000000000000 := by
    change ‖(a:ℂ)+ GaussianInt.toComplex (-k) * u+GaussianInt.toComplex 0 * v‖ ≤ _
    rw [map_neg,map_zero,zero_mul,add_zero]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_neg]
    nlinarith only [ha,mul_le_mul hk.le hu (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 40000000000)]
  have hb : (0:ℝ) ≤ B := by exact_mod_cast h.1.le
  have hh : (d.norm:ℝ)^5 * 15000000000000000^2 * (weight (adj V):ℝ) <
      ((nm V).norm:ℝ) * (B:ℝ)^10 := by exact_mod_cast h.2
  have hp : (0:ℝ) ≤ d.norm := by exact_mod_cast GaussianInt.norm_nonneg d
  have hs : (0:ℝ) ≤ (nm V).norm := by exact_mod_cast GaussianInt.norm_nonneg _
  change ‖F X‖ < _
  apply lt_of_pow_lt_pow_left₀ 10 hb
  by_contra! hn
  apply hh.not_ge
  refine (mul_le_mul_of_nonneg_left hn hs).trans ?_
  rw [q']
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ho 2)
    (pow_nonneg hp _)) (wtBound (adj V) hu hv) (sq_nonneg _) (by positivity)

end Cb
namespace Cb

variable {e f : G}

def Shape (e f : G) : Prop :=
  1 ≤ (e*f^2).norm ∧ (e*f^2).norm ≤ 21^6 ∧
  1 ≤ (f*e^2).norm ∧ (f*e^2).norm ≤ 5^6 ∧ f ≠ 0

set_option maxHeartbeats 2000000 in
lemma evalSize (X V : Cb e f) (a k d : G) (B : ℤ)
    (he : V*X^5 = base e f d^5 * obj e f a k) (h : fit V d B)
    (shape : Shape e f) (ha : ‖(a:ℂ)‖ < 14900000000000000)
    (hk : ‖(k:ℂ)‖ < 40000000000) : small B (asVec X) := by
  obtain ⟨a1,a2,a3,a4,hf⟩ := shape
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((e*f^2:G):ℂ) (by decide : 0 < 3)
  let v := u^2/(f:ℂ)
  have hfn : (f:ℂ) ≠ 0 := mt GaussianInt.toComplex_eq_zero.mp hf
  have h0 : u^3 = (e:ℂ)*f^2 := by
    rw [hu,GaussianInt.toComplex_mul,map_pow]
  have h1 : u*u=(f:ℂ)*v := by unfold v; field_simp
  have h2 : u*v=(e:ℂ)*f := by unfold v; field_simp; linear_combination h0
  have h3 : v*v=(e:ℂ)*u := by unfold v; field_simp; linear_combination u*h0
  have hv : v^3 = ((f*e^2:G):ℂ) := by
    rw [GaussianInt.toComplex_mul,map_pow,pow_succ,sq,h3,mul_assoc,h2]
    ring
  obtain ⟨ulo,uhi⟩ := rootBound (B:=21) (by decide) hu ⟨a1,a2⟩
  obtain ⟨vlo,vhi⟩ := rootBound (B:=5) (by decide) hv ⟨a3,a4⟩
  let r := Complex.exp (2*Real.pi*Complex.I/3)
  have hr : IsPrimitiveRoot r 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hr1 : r^2+r+1=0 := by
    apply (mul_eq_zero.mp (show (r^2+r+1)*(r-1) = 0 by
      linear_combination hr.pow_eq_one)).resolve_right
    exact sub_ne_zero.mpr (hr.ne_one (by decide))
  have hr2 : ‖r‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (3:ℕ) ≠ 0)).mp
    rw [← norm_pow,hr.pow_eq_one,norm_one,one_pow]
  have H := boundEval X V a k d B he h
  apply fourier _ u v r _ ulo vlo hr1 hr2 (H _ _ uhi vhi h1 h2 h3 ha hk)
  · apply H _ _ _ _ _ _ _ ha hk
    · simpa [norm_mul,hr2] using uhi
    · simpa [norm_mul,norm_pow,hr2] using vhi
    · linear_combination r^2*h1
    · linear_combination (u*v)*hr.pow_eq_one + h2
    · linear_combination r*v^2*hr.pow_eq_one + r*h3
  · apply H _ _ _ _ _ _ _ ha hk
    · simpa [norm_mul,norm_pow,hr2] using uhi
    · simpa [norm_mul,hr2] using vhi
    · linear_combination r*u^2*hr.pow_eq_one + r*h1
    · linear_combination (u*v)*hr.pow_eq_one + h2
    · linear_combination r^2*h3

end Cb
namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]

lemma addsLine {m t : G} {b v : Vec} (ht : IsCoprime m t)
    (hm : onLine m b v) (hu : onLine t b v) : onLine (m*t) b v := by
  obtain ⟨x,h1,h2,h3⟩ := hm
  obtain ⟨y,g1,g2,g3⟩ := hu
  obtain ⟨u,w,hw⟩ := id ht
  let z := x*w*t + y*u*m
  have aux (a b : G) (h : m ∣ a-b*x) (g : t ∣ a-b*y) : m*t ∣ a-b*z := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := g
    refine ⟨p*w+q*u,?_⟩
    dsimp [z]
    linear_combination w*t*hp + u*m*hq - a*hw
  exact ⟨z,aux _ _ h1 g1,aux _ _ h2 g2,aux _ _ h3 g3⟩

def boost (V Y : Cb e f) (d m u : G) : Prop :=
  IsCoprime m u ∧ (u=1 ∨ (3:G)*u ∣ d ∧ IsCoprime u (adj V).x ∧
    u ∣ Y.x-(adj V).x ∧ u ∣ Y.y-(adj V).y ∧ u ∣ Y.z-(adj V).z)

set_option maxHeartbeats 900000 in
lemma plusLine (φ : Cb e f →+* 𝓞 K) (S : Setup φ) (V X Y A : Cb e f)
    (d m u : G) (hv : boost V Y d m u)
    (he : V*X^5 = base e f d^5*A) (hl : onLine m (asVec Y) (asVec X)) :
    onLine (m*u) (asVec Y) (asVec X) := by
  rcases hv with ⟨hm,rfl|⟨h,hc,hx,hy,hz⟩⟩
  · rwa [mul_one]
  apply addsLine hm hl
  have eq : φ (base e f d)^5 ∣ φ (V*X)^5 := by
    refine ⟨φ (V^4*A),?_⟩
    rw [← map_pow,← map_pow,← map_mul]
    congr 1
    linear_combination V^4*he
  obtain ⟨z,hz'⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp eq
  obtain ⟨Z,hZ⟩ := S.index3 z
  obtain ⟨s,hs⟩ := h
  have hw : V*X=base e f u*(base e f s*Z) := by
    apply S.inj
    rw [hz',hs,map_mul (base e f),map_mul (base e f),map_ofNat,map_mul,map_mul,map_mul,map_mul,hZ,map_ofNat]
    ring
  let Q := base e f s*Z
  have hY : u ∣ (V*X).y := by rw [hw];exact ⟨Q.y,by simp [Q,times,base]⟩
  have hZ' : u ∣ (V*X).z := by rw [hw];exact ⟨Q.z,by simp [Q,times,base]⟩
  have h1 : u ∣ (adj V).x*X.y-(adj V).y*X.x := by
    convert dvd_sub (dvd_mul_of_dvd_right hY V.x) (dvd_mul_of_dvd_right hZ' (e*V.z)) using 1
    simp only [times,adj];ring
  have h2 : u ∣ (adj V).x*X.z-(adj V).z*X.x := by
    convert dvd_sub (dvd_mul_of_dvd_right hZ' V.x) (dvd_mul_of_dvd_right hY (f*V.y)) using 1
    simp only [times,adj];ring
  obtain ⟨r,l,hr⟩ := id hc
  have aux (a b c : G) (h1 : u ∣ (adj V).x*a-b*X.x) (h2 : u ∣ c-b) :
      u ∣ a-c*(l*X.x) := by
    obtain ⟨p,hp⟩ := h1
    obtain ⟨q,hq⟩ := h2
    refine ⟨p*l+r*a-q*l*X.x,?_⟩
    linear_combination l*hp - a*hr - l*X.x*hq
  exact ⟨l*X.x,aux X.x _ _ (by rw [sub_self];exact dvd_zero _) hx,aux _ _ _ h1 hy,aux _ _ _ h2 hz⟩
end Cb
namespace Cb
lemma atThree {R : Type} [CommRing R] (e f : R) (hn : (3:R)^20=0) : good e f := by
  intro X b hb h5
  let u : Cb e f := ⟨0,1,0⟩
  let v : Cb e f := ⟨0,0,1⟩
  let B := base e f
  have ht : B 3 ∣ ((3:ℕ):Cb e f) := by rw [map_ofNat,Nat.cast_ofNat]
  have decomp : X = B X.x + B X.y*u + B X.z*v := by
    change X = (⟨X.x,0,0⟩ : Cb e f) + ⟨X.y,0,0⟩ * u + ⟨X.z,0,0⟩ * v
    apply Cb.eq <;> simp [u,v,times,plus]
  have hp : Nat.Prime 3 := by decide
  let c := X.x^3+X.y^3*(e*f^2)+X.z^3*(f*e^2)
  have h : B 3 ∣ X^3-B c := by
    have H := dvd_add (reduceAdd hp ht (B X.x+B X.y*u) (B X.z*v))
      (reduceAdd hp ht (B X.x) (B X.y*u))
    conv => rhs; lhs; lhs; rw [decomp]
    unfold c
    rw [map_add,map_add,map_mul B (X.y^3),map_mul B (X.z^3),map_pow B X.x,map_pow B X.y,map_pow B X.z]
    rw [mul_pow (B X.z),mul_pow (B X.y),show u^3=B (e*f^2) from cubeU e f,
      show v^3=B (f*e^2) from cubeV e f] at H
    convert H using 1
    ring
  have hh := increase hp _ ht _ _ h 19
  rw [← map_pow,hn,map_zero,zero_dvd_iff,sub_eq_zero,← pow_mul,
    show (3:ℕ)*3^19=5*697356880+1 by decide,pow_succ,pow_mul,h5] at hh
  obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp (hb.pow 697356880)
  refine ⟨s*c^(3^19),?_⟩
  change X=B _
  rw [map_mul,map_pow,← hh,← mul_assoc,← map_pow,← map_mul,mul_comm s,hs,map_one,one_mul]

lemma anyThree (e f : G) : ok ((3:G)^17) e f := by
  apply atThree
  rw [← map_ofNat (proj ((3:G)^17)) 3,← map_pow]
  exact (pzero _ _).mpr (pow_dvd_pow _ (by decide))
end Cb
namespace Cb
set_option maxHeartbeats 2300000 in
lemma offShift {f : G} (r : G) (h : r^3+2*f=0) (hg : IsCoprime (3:G) f)
    (X : Cb 1 f) (hn : (3:G)^3 ∣ nm X) : ∃ Y, X=base 1 f 3*Y := by
  obtain ⟨x,y,z⟩ := X
  obtain ⟨t,ht⟩ := hn
  simp only [nm,one_mul] at ht
  obtain ⟨u,hu⟩ := prime3.dvd_of_dvd_pow (show (3:G) ∣ (x+r*z+r^2*y)^3 from
    ⟨9*t-(-f^2*y^3+3*f*x*y*z+f*z^3+r^2*(2*f*y^2*z-x^2*y-x*z^2)+
      r*(2*f*x*y^2+2*f*y*z^2-x^2*z)),by
        linear_combination ht - (2*f*y^3-r^3*y^3-3*r^2*y^2*z+r*(-3*x*y^2-3*y*z^2)-6*x*y*z-z^3)*h⟩)
  rw [show x=3*u-r*z-r^2*y by linear_combination hu] at ht
  obtain ⟨w,hw⟩ := prime3.dvd_of_dvd_pow (hg.dvd_of_dvd_mul_left
    (show (3:G) ∣ f*(z-r*y)^3 from ⟨3*t-(-f^2*y^3-5*f*u*y*z+r^2*(-3*u^2*y+u*z^2)+
      r*(-2*f*u*y^2+2*f*y*z^2-3*u^2*z)+3*u^3),by
        apply mul_left_cancel₀ prime3.ne_zero
        linear_combination ht - (5*f*y^3-r^3*y^3-3*r^2*y^2*z+r*(9*u*y^2-3*y*z^2)+18*u*y*z-z^3)*h⟩))
  rw [show z=3*w+r*y by linear_combination hw] at ht
  obtain ⟨v,hv⟩ := prime3.dvd_of_dvd_pow (hg.pow_right.dvd_of_dvd_mul_left
    (show (3:G) ∣ f^2*y^3 from ⟨t-(-2*f^2*y^3-9*f*u*w*y+3*f*w^3+
      r^2*(4*f*w*y^2-2*u^2*y+3*u*w^2)+r*(-3*f*u*y^2+6*f*w^2*y-3*u^2*w)+u^3),by
        apply mul_left_cancel₀ (pow_ne_zero 2 prime3.ne_zero)
        linear_combination ht - (23*f*y^3-8*r^3*y^3-36*r^2*w*y^2+r*(36*u*y^2-54*w^2*y)+108*u*w*y-27*w^3)*h⟩))
  exact ⟨⟨u-r*w-2*r^2*v,v,w+r*v⟩, by
    apply Cb.eq <;> simp only [base,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
      times,zero_mul,mul_zero,add_zero]
    · linear_combination hu - r*hw - 2*r^2*hv
    · exact hv
    · linear_combination hw + r*hv⟩
end Cb
namespace Cb
def th : G := ⟨3,-2⟩
def valTh : G →+* ZMod 13 := Zsqrtd.lift (d := -1) ⟨8,by decide⟩
lemma thZero (x : G) : valTh x = 0 ↔ th ∣ x := by
  constructor
  · intro h
    have hh : ((x.re + 8*x.im : ℤ) : ZMod 13)=0 := by
      change (x.re:ZMod 13)+x.im*8=0 at h
      push_cast
      linear_combination h
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hh
    refine ⟨⟨3*k-2*x.im,2*k-x.im⟩,?_⟩
    apply Zsqrtd.ext <;> simp [th] <;> omega
  · rintro ⟨y,rfl⟩
    rw [map_mul,show valTh th=0 by decide,zero_mul]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 12000 in
lemma smallTh : ∀ x y z : ZMod 13,
    let X : Cb (1:ZMod 13) 7 := ⟨x,y,z⟩
    (X^5).y=0 → (X^5).z=0 → y=0 ∧ z=0 := by decide +kernel

lemma goodTh : ok (th^17) 1 ⟨-1,1⟩ := by
  let m := th^17
  let e := proj m 1
  let f := proj m ⟨-1,1⟩
  let r : Q m →+* ZMod 13 := Ideal.Quotient.lift _ valTh (by
    intro x hx
    exact (thZero x).mpr ((dvd_pow_self th (by decide : (17:ℕ) ≠ 0)).trans
      (Ideal.mem_span_singleton.mp hx)))
  have ker (x : Q m) (hx : r x = 0) : proj m th ∣ x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact map_dvd (proj m) ((thZero y).mp hx)
  intro X b hb h5
  change X^5 = base e f b at h5
  have he := congrArg (lift e f r) h5
  rw [map_pow,liftBase] at he
  have H (a d : ZMod 13) (ha : a=1) (hd : d=7) (Y : Cb a d) (hy : Y^5=base _ _ (r b)) :
      Y.y=0 ∧ Y.z=0 := by
    subst a d
    exact smallTh Y.x Y.y Y.z (congrArg Cb.y hy) (congrArg Cb.z hy)
  have hy := H (r e) (r f) (by change valTh 1=1;decide)
    (by change valTh ⟨-1,1⟩=7;decide) _ he
  obtain ⟨u,hu⟩ := ker _ hy.1
  obtain ⟨v,hv⟩ := ker _ hy.2
  apply scalarLift (p:=13) (n:=16) (j:=133083321836635968) (by decide) (by decide)
    (t:=proj m th) (by rw [← map_natCast (proj m)];exact map_dvd _ (show th ∣ ((13:ℕ):G) from
      ⟨⟨3,2⟩,by decide⟩)) (by rw [← map_pow];exact (pzero _ _).mpr dvd_rfl) X X.x b hb _ h5
  refine ⟨⟨0,u,v⟩,?_⟩
  change X - (⟨X.x,0,0⟩ : Cb e f) = (⟨proj m th,0,0⟩ : Cb e f)*⟨0,u,v⟩
  apply Cb.eq <;> simp [sub_eq_add_neg,opp,plus,times,hu,hv]
end Cb



def bad (c : G) : Prop :=
  ∃ a b : G, 2 ≤ b.norm.natAbs ∧ b.norm.natAbs ≤ 25409468479949090007 ∧
    IsCoprime a c ∧ IsCoprime b c ∧ a ^ 3 + b ^ 5 = c ^ 17

def ts : List ℕ := [730, 746, 890, 962, 1018, 1090, 1098, 1250, 1306, 1450, 1458, 1466, 1602, 1682, 1850, 1898, 1954, 1970, 2026, 2098, 2122, 2250, 2258, 2314, 2330, 2386, 2458, 2474, 2482, 2554, 2682, 2690, 2762, 2834, 2858, 2890, 2930, 3034, 3050, 3106, 3250, 3314, 3362, 3370, 3394, 3538, 3698, 3754, 3770, 3802, 3842, 3970, 4050, 4058, 4162, 4250, 4258, 4274, 4330, 4338, 4346, 4394, 4418, 4450, 4490, 4562, 4570, 4610, 4802, 4810, 4834, 4850, 5050, 5066, 5122, 5194, 5210, 5274, 5338, 5410, 5450, 5458, 5570, 5650, 5674, 5770, 5906, 5930, 6050, 6058, 6074, 6250, 6266, 6290, 6362, 6370, 6410, 6434, 6458, 6530, 6562, 6698, 6730, 6778, 6850, 6866, 6922, 6938, 6962, 6994, 7010, 7034, 7066, 7082, 7154, 7250, 7354, 7442, 7450, 7514, 7570, 7730, 7786, 7850, 7922, 7930, 7946, 8002, 8090, 8362]
def reps : List G := [⟨21,17⟩,⟨27,1⟩,⟨25,11⟩,⟨23,19⟩,⟨29,7⟩,⟨29,11⟩,⟨31,1⟩,⟨27,17⟩,⟨27,19⟩,⟨33,1⟩,⟨33,3⟩,⟨25,25⟩,⟨31,17⟩,⟨35,5⟩,⟨35,9⟩,⟨33,19⟩,⟨35,15⟩,⟨37,9⟩,⟨27,27⟩,⟨29,25⟩,⟨39,9⟩,⟨29,29⟩,⟨41,1⟩,⟨35,25⟩,⟨41,13⟩,⟨43,1⟩,⟨37,23⟩,⟨43,7⟩,⟨35,27⟩,⟨41,17⟩,⟨43,11⟩,⟨45,1⟩,⟨37,27⟩,⟨41,21⟩,⟨39,27⟩,⟨45,15⟩,⟨47,7⟩,⟨35,33⟩,⟨45,17⟩,⟨37,31⟩,⟨47,11⟩,⟨45,19⟩,⟨37,33⟩,⟨43,25⟩,⟨39,31⟩,⟨49,9⟩,⟨45,23⟩,⟨51,9⟩,⟨43,29⟩,⟨49,17⟩,⟨49,19⟩,⟨47,25⟩,⟨53,5⟩,⟨53,7⟩,⟨39,37⟩,⟨51,17⟩,⟨53,9⟩,⟨49,23⟩,⟨53,11⟩,⟨53,15⟩,⟨55,3⟩,⟨41,37⟩,⟨47,29⟩,⟨55,5⟩,⟨55,9⟩,⟨45,35⟩,⟨53,21⟩,⟨55,15⟩,⟨57,1⟩,⟨55,17⟩,⟨41,41⟩,⟨49,31⟩,⟨43,39⟩,⟨57,11⟩,⟨45,37⟩,⟨53,27⟩,⟨57,17⟩,⟨43,43⟩,⟨55,27⟩,⟨49,37⟩,⟨53,31⟩,⟨59,17⟩,⟨61,7⟩,⟨61,9⟩,⟨59,19⟩,⟨61,11⟩,⟨51,37⟩,⟨63,1⟩,⟨45,45⟩,⟨63,9⟩,⟨47,43⟩,⟨61,21⟩,⟨49,43⟩,⟨55,35⟩,⟨61,23⟩,⟨65,5⟩,⟨63,17⟩,⟨65,7⟩,⟨53,39⟩,⟨63,19⟩,⟨57,33⟩,⟨61,25⟩,⟨65,11⟩,⟨55,37⟩,⟨65,13⟩,⟨47,47⟩,⟨51,43⟩,⟨61,27⟩,⟨65,15⟩,⟨53,41⟩,⟨67,1⟩,⟨61,29⟩,⟨59,33⟩,⟨67,9⟩,⟨49,47⟩,⟨67,11⟩,⟨49,49⟩,⟨51,47⟩,⟨61,33⟩,⟨63,29⟩,⟨69,7⟩,⟨53,45⟩,⟨59,37⟩,⟨65,25⟩,⟨67,19⟩,⟨55,45⟩,⟨69,17⟩,⟨71,3⟩,⟨65,29⟩,⟨71,5⟩,⟨69,19⟩,⟨71,9⟩,⟨63,35⟩,⟨53,49⟩,⟨71,13⟩,⟨57,45⟩,⟨63,37⟩,⟨73,3⟩,⟨53,51⟩,⟨73,9⟩,⟨65,35⟩,⟨67,31⟩,⟨73,11⟩,⟨57,47⟩,⟨61,43⟩,⟨71,23⟩,⟨57,49⟩,⟨63,41⟩,⟨75,5⟩,⟨75,7⟩,⟨71,27⟩,⟨73,21⟩,⟨65,41⟩,⟨61,47⟩,⟨77,1⟩,⟨55,55⟩,⟨77,11⟩,⟨57,53⟩,⟨73,27⟩,⟨65,43⟩,⟨65,45⟩,⟨75,25⟩,⟨79,3⟩,⟨71,35⟩,⟨79,5⟩,⟨59,53⟩,⟨73,31⟩,⟨77,19⟩,⟨79,7⟩,⟨79,11⟩,⟨63,49⟩,⟨77,21⟩,⟨71,37⟩,⟨79,13⟩,⟨65,47⟩,⟨77,23⟩,⟨61,53⟩,⟨79,17⟩,⟨71,39⟩,⟨81,1⟩,⟨67,47⟩,⟨73,37⟩,⟨59,57⟩,⟨81,13⟩,⟨63,53⟩,⟨73,39⟩,⟨75,35⟩,⟨81,17⟩,⟨79,25⟩,⟨81,19⟩,⟨83,7⟩,⟨59,59⟩,⟨63,55⟩,⟨75,37⟩,⟨73,41⟩,⟨83,11⟩,⟨65,53⟩,⟨71,45⟩,⟨79,29⟩,⟨77,35⟩,⟨65,55⟩,⟨71,47⟩,⟨83,19⟩,⟨85,5⟩,⟨73,45⟩,⟨61,61⟩,⟨71,49⟩,⟨63,59⟩,⟨77,39⟩,⟨85,15⟩,⟨67,55⟩,⟨83,25⟩,⟨85,17⟩,⟨69,53⟩,⟨87,1⟩,⟨73,49⟩,⟨83,29⟩,⟨69,55⟩,⟨81,35⟩,⟨71,53⟩,⟨83,31⟩,⟨85,25⟩,⟨79,41⟩,⟨89,1⟩,⟨73,51⟩,⟨81,37⟩,⟨87,19⟩,⟨89,3⟩,⟨65,61⟩,⟨89,5⟩,⟨89,9⟩,⟨79,43⟩,⟨89,13⟩,⟨89,21⟩,⟨91,9⟩]


lemma flip (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨x,-y⟩ := by
  obtain ⟨a,b,h1,h2,ha,h3,h4⟩ := hb
  let f := starRingEnd G
  have hn : (f b).norm.natAbs = b.norm.natAbs := by
    rw [normxy, normxy]
    change b.re.natAbs ^ 2 + (-b.im).natAbs ^ 2 = _
    rw [Int.natAbs_neg]
  have he := congrArg f h4
  rw [map_add, map_pow, map_pow, map_pow] at he
  exact ⟨f a,f b,hn.symm ▸ h1,hn.symm ▸ h2,ha.map f,h3.map f,he⟩

lemma rot (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨-y,x⟩ := by
  obtain ⟨a,b,h1,h2,ha,h3,h4⟩ := hb
  have hJ : IsUnit J := isUnit_iff_exists_inv.mpr ⟨-J, by decide⟩
  have hn : (J*b).norm.natAbs = b.norm.natAbs := by
    rw [Zsqrtd.norm_mul, show J.norm = 1 by decide, one_mul]
  have e : (⟨-y,x⟩ : G) = J * ⟨x,y⟩ := by
    apply Zsqrtd.ext
    · change -y = 0*x + (-1:ℤ)*1*y
      ring
    · change x = 0*y + 1*x
      ring
  rw [e]
  refine ⟨(-J)*a,J*b,by rwa [hn],by rwa [hn],(isCoprime_mul_units_left hJ.neg hJ _ _).mpr ha,
    (isCoprime_mul_units_left hJ hJ _ _).mpr h3,?_⟩
  rw [mul_pow,mul_pow,mul_pow,show (-J) ^ 3 = J by decide,
    show J^5 = J by decide, show J^17 = J by decide, ← mul_add,h4]

lemma swap (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨y,x⟩ := by
  simpa only [neg_neg] using rot _ _ (flip _ _ hb)

lemma posIm (x y : ℤ) (hb : bad ⟨x,y⟩) : bad ⟨x,y.natAbs⟩ := by
  rcases le_total 0 y with hy|hy
  · simpa only [Int.natCast_natAbs, abs_of_nonneg hy]
  · simpa only [Int.natCast_natAbs, abs_of_nonpos hy] using flip _ _ hb

def code : ℕ := 19386284415916351754079089178450564925773557739512815376107768117149610656618575273884603448133414297106175661130875725686731759821533044516655456298204250074980455031201513252962635416212040821512426607054223525883260584193412893510603782065713127842626241265099852839595329609006394405707449346443816162437181765755319884001389120439652081200384862321645151282328413721853952 + ((310180550654661628065331366720962455289681965826648025088635668278531785340981880798169494522829227296995767288626179302578347833269033095752018863125241678705014965948060760082124264544570983251865437437001167247482794524176860494095404725691333101465612817740432061577733785339924169687231204724686397346606203601949840674132086773828706001976380212642759708327471092003242048 + ((75727673499742122957213021309102383625655128192284830678644368293335001167859124705411788106685058991364368148977674992868311437138634918329259434877226200536431564136568405044241412582380369689194020529425200061596339122141532117567182012501225823528421219227467428881748974930582831485499690304661493325278739366876015886848304707714235732926667460101173142647605406203904 + ((341047122154763029116598494584324191509707538499700127011913141457498859750782739103703008830807200850195750905084728498374450788778429681884536295405595533678963418872243159162946814005261770569566105882036633007178051907144208835233640866401816240927588333458151142995769468162622331389785329458295727149538522769439592664357680458652897275941464286368686048565569881470840148829164011520 + ((4962889106285828288865839244835272319733959903496830507516085915525722494380815118571559752480763366222464475599027022369936328961759495953782382958952861559175497116733300407142900987598409303204723346347663913300797320525407686210734544035789385800356476053627859423532167028872729703537643535895651321584895267039993642820940728405980183967156442818678219871114101869938476032 + ((1332215320917043100974632299908767265195547049906612639227076826825123987442159972634238002678000631540036128894995440868189532199002406912981209064362545236429332175886622423385639843865952433088308019400499675534540066487024745032761973910510149079205650609093762973723720286931667973185530581577288402010632274638675480921008482734571396751069202219819939700993727051523400640659193856 + ((15095849699286165408966218323953075563667684881665761713504825200982496649568595410333799846349781638787402499138090917036868133081285650158911514327398952733216549634048) <<< 1300)) <<< 1300)) <<< 1300)) <<< 1300)) <<< 1300)) <<< 1300)
set_option maxRecDepth 8000 in
lemma listedCode : ∀ n ∈ ts, code >>> n % 2 = 1 := by decide +kernel
def region (l : List ℕ) := ∀ x ∈ l, ∀ y : Fin 92, y.val ≤ x →
    code >>> (x^2 + y.val^2) % 2 = 1 → (⟨(x:ℤ),y.val⟩ : G) ∈ reps
lemma region.merge {a b : List ℕ} (x : region a) (y : region b) : region (a++b) :=
  fun i hi => (List.mem_append.mp hi).elim (x i) (y i)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone0 : region [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone10 : region [10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone20 : region [20, 21, 22, 23, 24, 25, 26, 27, 28, 29] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone30 : region [30, 31, 32, 33, 34, 35, 36, 37, 38, 39] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone40 : region [40, 41, 42, 43, 44, 45, 46, 47, 48, 49] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone50 : region [50, 51, 52, 53, 54, 55, 56, 57, 58, 59] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone60 : region [60, 61, 62, 63, 64, 65, 66, 67, 68, 69] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone70 : region [70, 71, 72, 73, 74, 75, 76, 77, 78, 79] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone80 : region [80, 81, 82, 83, 84, 85, 86, 87, 88, 89] := by unfold region; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
lemma zone90 : region [90, 91] := by unfold region; decide +kernel
lemma regionOK : region (List.range 92) := zone0 |>.merge zone10 |>.merge zone20 |>.merge zone30 |>.merge zone40 |>.merge zone50 |>.merge zone60 |>.merge zone70 |>.merge zone80 |>.merge zone90
lemma table : ∀ x y : Fin 92, y.val ≤ x.val →
    x.val^2 + y.val^2 ∈ ts → (⟨x.val,y.val⟩ : G) ∈ reps :=
  fun x y hy hn => regionOK _ (List.mem_range.mpr x.isLt) y hy (listedCode _ hn)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma reduce (c : G) (hc : c.norm.natAbs ∈ ts) (hb : bad c) :
    ∃ z ∈ reps, bad z := by
  obtain ⟨x,y⟩ := c
  rw [normxy] at hc
  change x.natAbs^2 + y.natAbs^2 ∈ ts at hc
  have small : ∀ n ∈ ts, n < 8464 := by
    decide +kernel
  have h := small _ hc
  have lt (t : ℕ) (ht : t^2 < 8464) : t < 92 := by nlinarith
  let u : Fin 92 := ⟨x.natAbs,lt _ (by omega)⟩
  let v : Fin 92 := ⟨y.natAbs,lt _ (by omega)⟩
  have hp := posIm _ _ (swap _ _ (posIm _ _ hb))
  rcases le_total u.val v.val with h'|h'
  · rw [add_comm] at hc
    exact ⟨_,table v u h' hc,hp⟩
  · exact ⟨_,table u v h' hc,swap _ _ hp⟩
namespace Cb

variable {e f : G}

def Reject (c k d : G) (V : Cb e f) :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : Cb e f →+* 𝓞 K), Setup φ → ∀ (a : G) (X : Cb e f), IsCoprime a c → ‖(a:ℂ)‖ < 14900000000000000 →
    V*X^5 = base e f d^5 * obj e f a k → False

end Cb
namespace Cb
variable {e f : G}

def Fy (e f x y z : G) :=
  5*x^4*y + (e*z)^3*f*z^2 +
    5*(e*z)*z*(2*x^3+2*e*f^2*y^3+4*e*f*x*y*z) +
    5*(e*f*y)*y*(f*x*y^2+6*x^2*z)

set_option maxHeartbeats 1300000 in
lemma fifthCoord (X : Cb e f) :
    (X^5).y=Fy e f X.x X.y X.z ∧ (X^5).z=Fy f e X.x X.z X.y ∧
    (5:G) ∣ (X^5).x-X.x^5 := by
  let x := X.x
  let y := X.y
  let z := X.z
  refine ⟨?_,?_,e^3*f^2*y*z^4+e^2*f^3*y^4*z+6*e^2*f^2*x*y^2*z^2+
    2*e^2*f*x^2*z^3+2*e*f^2*x^2*y^3+4*e*f*x^3*y*z,?_⟩ <;>
    simp only [Fy,x,y,z,pow_succ,pow_zero,times,z1] <;> ring

lemma step5 {p q : G} (hp : Prime p) (h : (5:G)=p*q) (hq : IsCoprime q p)
    (a b x y z : G) (n : ℕ) (hx : IsCoprime x p) (hy : p^n ∣ y) (hz : p^n ∣ z)
    (ha : p ∣ a*z) (hb : p ∣ a*b*y) (hv : p^(n+2) ∣ Fy a b x y z) : p^(n+1) ∣ y := by
  have hu : p ∣ (5:G) := ⟨q,h⟩
  have h1 : p^(n+2) ∣ (a*z)^3*b*z^2 := by
    rw [pow_add, mul_comm ((a*z)^3*b),sq z]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_left
      (dvd_trans (pow_dvd_pow_of_dvd ha 2) (pow_dvd_pow _ (by decide : 2 ≤ 3))) _)
  have h2 (r s t : G) (hr : p ∣ r) (hs : p^n ∣ s) :
      p^(n+2) ∣ 5*r*s*t := by
    rw [pow_add,mul_comm (p^n),sq p]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul hu hr) hs) _
  unfold Fy at hv
  have hm := (dvd_add_left (h2 _ _ _ hb hy)).mp hv
  have hl := (dvd_add_left (h2 _ _ _ ha hz)).mp hm
  have hk := (dvd_add_left h1).mp hl
  rw [show n+2=n+1+1 by omega,pow_succ',h,mul_assoc,mul_assoc] at hk
  have ht : p^(n+1) ∣ (q*x^4)*y := by
    rw [mul_assoc]
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hk
  exact (hq.mul_left hx.pow_left).symm.pow_left.dvd_of_dvd_mul_left ht

def lost (e f M m : G) :=
  ∀ Z : Cb e f, IsCoprime (Z^5).x M → M ∣ (Z^5).y → M ∣ (Z^5).z →
    m ∣ Z.y ∧ m ∣ Z.z

lemma lost5 {p q : G} (hp : Prime p) (h : (5:G)=p*q) (hq : IsCoprime q p)
    (init : ∀ X : Cb e f, p^2 ∣ (X^5).y → p^2 ∣ (X^5).z →
      p ∣ X.y ∧ p ∣ X.z ∨ p ∣ e*f)
    (n : ℕ) : lost e f (p^(n+1)) (p^n) := by
  induction n with
  | zero => intro X _ _ _;simp
  | succ n ih =>
    intro X hc hy hz
    have ps : p^(n+1) ∣ p^(n+1+1) := pow_dvd_pow p (by omega)
    obtain ⟨ha,hb⟩ := ih X (hc.of_isCoprime_of_dvd_right ps) (ps.trans hy) (ps.trans hz)
    have hp' : p ∣ p^(n+1+1) := dvd_pow_self _ (by omega)
    have hcp := hc.of_isCoprime_of_dvd_right hp'
    have hx : IsCoprime X.x p := by
      apply IsCoprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hx
      have hh := dvd_add (dvd_trans (show p ∣ (5:G) from ⟨_,h⟩) (fifthCoord X).2.2)
        (dvd_pow hx (by decide : (5:ℕ) ≠ 0))
      rw [sub_add_cancel] at hh
      exact (hp.coprime_iff_not_dvd.mp hcp.symm) hh
    have h2 : p^2 ∣ p^(n+1+1) := pow_dvd_pow p (by omega)
    have tr := init X (h2.trans hy) (h2.trans hz)
    rw [(fifthCoord X).1] at hy
    rw [(fifthCoord X).2.1] at hz
    have stepY := step5 hp h hq e f _ _ _ n hx ha hb
    have stepZ := step5 hp h hq f e _ _ _ n hx hb ha
    rcases tr with ⟨u,v⟩ | w
    · exact ⟨stepY (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right u _) hy,
        stepZ (dvd_mul_of_dvd_right u _) (dvd_mul_of_dvd_right v _) hz⟩
    have y2 (h0 : p ∣ e*X.z) := stepY h0 (dvd_mul_of_dvd_left w _) hy
    rw [mul_comm e f] at w
    have z2 (h0 : p ∣ f*X.y) := stepZ h0 (dvd_mul_of_dvd_left w _) hz
    have h3 : p ∣ p^(n+1) := dvd_pow_self _ (by omega)
    rcases hp.dvd_mul.mp w with hf|he
    · have h4 := z2 (dvd_mul_of_dvd_left hf _)
      exact ⟨y2 (dvd_mul_of_dvd_right (h3.trans h4) _),h4⟩
    · have h4 := y2 (dvd_mul_of_dvd_left he _)
      exact ⟨h4,z2 (dvd_mul_of_dvd_right (h3.trans h4) _)⟩
end Cb
namespace Cb
variable {e f : G}

lemma init5 (x : G) (p : G) (hp : p = ⟨2,1⟩) :
    let F : G →+* ZMod 5 := Zsqrtd.lift (d := -1) ⟨-2,by decide⟩
    F x = 0 ↔ p ∣ x := by
  subst p
  intro F
  constructor
  · intro h
    have h0 : ((x.re - 2*x.im : ℤ) : ZMod 5) = 0 := by
      change (x.re:ZMod 5)+x.im*(-2)=0 at h
      push_cast
      linear_combination h
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
    refine ⟨⟨x.im+2*u,-u⟩,?_⟩
    apply Zsqrtd.ext <;> simp
    omega
  · rintro ⟨w,rfl⟩
    rw [map_mul,show F ⟨2,1⟩=0 by decide,zero_mul]

lemma special5 (e f : G) (X : Cb e f)
    (hy : (⟨2,1⟩:G)^2 ∣ (X^5).y) (hz : (⟨2,1⟩:G)^2 ∣ (X^5).z) :
    ((⟨2,1⟩:G) ∣ X.y ∧ (⟨2,1⟩:G) ∣ X.z) ∨ (⟨2,1⟩:G) ∣ e*f := by
  let F : G →+* ZMod 5 := Zsqrtd.lift (d := -1) ⟨-2,by decide⟩
  have ker (x : G) : F x = 0 ↔ (⟨2,1⟩:G) ∣ x := init5 x _ rfl
  rw [← ker,← ker,← ker,map_mul]
  by_cases hm : F e*F f = 0
  · exact .inr hm
  let L := lift e f F
  have ha : (⟨2,1⟩:G) ∣ (⟨2,1⟩:G)^2 := dvd_pow_self _ (by decide)
  have H : L X ^ 5 = base (F e) (F f) (F (X^5).x) := by
    rw [← map_pow]
    exact Cb.eq rfl ((ker _).mpr (ha.trans hy)) ((ker _).mpr (ha.trans hz))
  have H' : L X = base (F e) (F f) ((F (X^5).x)^5) := by
    rw [map_pow,← H,← pow_mul,frob,ite_eq_right hm]
  exact .inl ⟨congrArg Cb.y H',congrArg Cb.z H'⟩

lemma loses {M : G} (h : ok M e f) : lost e f M M := by
  intro Z he hy hz
  have hh : lift e f (proj M) Z ^ 5 = base _ _ (proj M (Z^5).x) := by
    rw [← map_pow]
    exact Cb.eq rfl ((pzero M _).mpr hy) ((pzero M _).mpr hz)
  obtain ⟨x,hx⟩ := h _ _ (punit he) hh
  exact ⟨(pzero _ _).mp (congrArg Cb.y hx),(pzero _ _).mp (congrArg Cb.z hx)⟩

lemma losses {M m N n : G} (h : lost e f M m) (g : lost e f N n) (cp : IsCoprime m n) :
    lost e f (M*N) (m*n) := by
  intro Z he hy hz
  obtain ⟨a,b⟩ := h Z he.of_mul_right_left ((dvd_mul_right _ _).trans hy) ((dvd_mul_right _ _).trans hz)
  obtain ⟨c,d⟩ := g Z he.of_mul_right_right ((dvd_mul_left _ _).trans hy) ((dvd_mul_left _ _).trans hz)
  exact ⟨cp.mul_dvd a c,cp.mul_dvd b d⟩

end Cb
namespace Cb
variable {e f : G}

lemma initOther (x : G) (p : G) (hp : p = ⟨2,-1⟩) :
    let F : G →+* ZMod 5 := Zsqrtd.lift (d := -1) ⟨2,by decide⟩
    F x = 0 ↔ p ∣ x := by
  subst p
  intro F
  constructor
  · intro h
    have h0 : ((x.re + 2*x.im : ℤ) : ZMod 5) = 0 := by
      change (x.re:ZMod 5)+x.im*2=0 at h
      push_cast
      linear_combination h
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
    refine ⟨⟨-x.im+2*u,u⟩,?_⟩
    apply Zsqrtd.ext <;> simp
    omega
  · rintro ⟨w,rfl⟩
    rw [map_mul,show F ⟨2,-1⟩=0 by decide,zero_mul]

lemma otherFive (e f : G) (X : Cb e f)
    (hy : (⟨2,-1⟩:G)^2 ∣ (X^5).y) (hz : (⟨2,-1⟩:G)^2 ∣ (X^5).z) :
    ((⟨2,-1⟩:G) ∣ X.y ∧ (⟨2,-1⟩:G) ∣ X.z) ∨ (⟨2,-1⟩:G) ∣ e*f := by
  let F : G →+* ZMod 5 := Zsqrtd.lift (d := -1) ⟨2,by decide⟩
  have ker (x : G) : F x = 0 ↔ (⟨2,-1⟩:G) ∣ x := initOther x _ rfl
  rw [← ker,← ker,← ker,map_mul]
  by_cases hm : F e*F f = 0
  · exact .inr hm
  let L := lift e f F
  have ha : (⟨2,-1⟩:G) ∣ (⟨2,-1⟩:G)^2 := dvd_pow_self _ (by decide)
  have H : L X ^ 5 = base (F e) (F f) (F (X^5).x) := by
    rw [← map_pow]
    exact Cb.eq rfl ((ker _).mpr (ha.trans hy)) ((ker _).mpr (ha.trans hz))
  have H' : L X = base (F e) (F f) ((F (X^5).x)^5) := by
    rw [map_pow,← H,← pow_mul,frob,ite_eq_right hm]
  exact .inl ⟨congrArg Cb.y H',congrArg Cb.z H'⟩

end Cb
namespace Cb
variable {M m e f : G}
lemma fromProj (z : G) (h : IsUnit (proj M z)) : IsCoprime z M := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
  change proj M z * proj M v = 1 at hu
  have ht : M ∣ z*v-1 := (pzero M _).mp (by rw [map_sub,map_mul,map_one,hu,sub_self])
  obtain ⟨x,hx⟩ := ht
  exact ⟨v,-x,by linear_combination hx⟩

set_option maxHeartbeats 700000 in
lemma direction (H : lost e f M m) (hm : m ∣ M)
    (X Y V : Cb e f) (a b : G)
    (ha : IsCoprime a M) (hb : IsCoprime b M)
    (h : lift e f (proj M) (V*X^5) = base _ _ (proj M a))
    (h' : lift e f (proj M) (V*Y^5) = base _ _ (proj M b)) :
    onLine m (asVec Y) (asVec X) := by
  let L := lift e f (proj M)
  let B := base (proj M e) (proj M f)
  obtain ⟨s,t,hs⟩ := hb
  have inv : proj M b * proj M s = 1 := by
    have ht := congrArg (proj M) hs
    rw [map_add,map_mul,map_mul,(pzero _ _).mpr dvd_rfl,mul_zero,add_zero,map_one,mul_comm] at ht
    exact ht
  let W := V*Y^4*base e f s
  let Z := X*W
  have hi : L Y * L W = 1 := by
    rw [← map_mul, show Y*W=V*Y^5*base e f s by unfold W;ring,map_mul]
    change L (V*Y^5)*lift e f (proj M) (base e f s)=1
    rw [liftBase,show L (V*Y^5) = B (proj M b) from h',← map_mul,inv,map_one]
  have he : L (Z^5) = B (proj M a * proj M s) := by
    have hV : L V * B (proj M s) = L W ^ 5 := by
      calc
        _ = L V * B (proj M s) * (L Y * L W)^5 := by rw [hi,one_pow,mul_one]
        _ = L (V*Y^5) * B (proj M s) * L W^5 := by rw [map_mul L V,map_pow L Y];ring
        _ = _ := by rw [show L (V*Y^5)=B (proj M b) from h',← map_mul,inv,map_one,one_mul]
    unfold Z
    rw [map_pow,map_mul,mul_pow,← hV,← mul_assoc,mul_comm (L X^5),← map_pow,← map_mul,
      show L (V*X^5)=B (proj M a) from h,← map_mul]
  have hu : IsUnit (proj M (Z^5).x) := by
    have ht : proj M (Z^5).x = proj M a * proj M s := congrArg Cb.x he
    rw [ht]
    exact (punit ha).mul (isUnit_iff_exists_inv.mpr ⟨proj M b,(mul_comm _ _).trans inv⟩)
  obtain ⟨hy,hz⟩ := H Z (fromProj _ hu) ((pzero M _).mp (congrArg Cb.y he))
    ((pzero M _).mp (congrArg Cb.z he))
  have he' : L (X-Y*Z) = 0 := by
    unfold Z
    rw [map_sub,map_mul,map_mul,mul_left_comm,hi,mul_one,sub_self]
  have hh : M ∣ (X-Y*Z).x ∧ M ∣ (X-Y*Z).y ∧ M ∣ (X-Y*Z).z :=
    ⟨(pzero M _).mp (congrArg Cb.x he'),(pzero M _).mp (congrArg Cb.y he'),
      (pzero M _).mp (congrArg Cb.z he')⟩
  simp only [sub_eq_add_neg,plus,opp,times] at hh
  simp only [← sub_eq_add_neg] at hh
  refine ⟨Z.x,?_,?_,?_⟩
  · change m ∣ X.x-Y.x*Z.x
    rw [← sub_add_cancel (X.x-Y.x*Z.x) (e*f*(Y.y*Z.z+Y.z*Z.y)),sub_sub]
    exact dvd_add (hm.trans hh.1) (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hz _)
      (dvd_mul_of_dvd_right hy _)) _)
  · have hd := dvd_add (hm.trans hh.2.1) (dvd_add (dvd_mul_of_dvd_right hy Y.x)
      (dvd_mul_of_dvd_right hz (e*Y.z)))
    convert hd using 1
    simp only [asVec]
    ring
  · have hd := dvd_add (hm.trans hh.2.2) (dvd_add (dvd_mul_of_dvd_right hz Y.x)
      (dvd_mul_of_dvd_right hy (f*Y.y)))
    convert hd using 1
    simp only [asVec]
    ring
end Cb
namespace Cb
variable {e f : G}

lemma normProduct (A B : Cb e f) : nm (A*B)=nm A*nm B := by
  have h : base e f (nm (A*B))=base e f (nm A*nm B) := by
    rw [map_mul,← adj_id,← adj_id,← adj_id,adjProd]
    ring
  exact congrArg Cb.x h

lemma normPower (A : Cb e f) (n : ℕ) : nm (A^n)=(nm A)^n := by
  induction n with
  | zero => simp [nm,z1]
  | succ n ih => rw [pow_succ,normProduct,ih,pow_succ]

lemma offThree (g : G) (h : f=3*g) (hg : IsCoprime (3:G) (g*e))
    (X : Cb e f) (hn : (3:G)^3 ∣ nm X) : ∃ Y, X=base e f 3*Y := by
  subst f
  obtain ⟨x,y,z⟩ := X
  obtain ⟨t,ht⟩ := hn
  simp only [nm] at ht
  obtain ⟨u,rfl⟩ := prime3.dvd_of_dvd_pow (show (3:G) ∣ x^3 from
    ⟨9*t-g*e*(3*g*y^3+e*z^3-3*x*y*z),by linear_combination ht⟩)
  obtain ⟨w,rfl⟩ := prime3.dvd_of_dvd_pow ((hg.mul_right hg.of_mul_right_right).dvd_of_dvd_mul_left
    (show (3:G) ∣ g*e*e*z^3 from ⟨3*t-3*u^3-g*e*(g*y^3-3*u*y*z),by
      apply mul_left_cancel₀ prime3.ne_zero
      linear_combination ht⟩))
  obtain ⟨v,rfl⟩ := prime3.dvd_of_dvd_pow ((hg.mul_right hg.of_mul_right_left).dvd_of_dvd_mul_left
    (show (3:G) ∣ g*e*g*y^3 from ⟨t-u^3-g*e*(3*e*w^3-3*u*y*w),by
      apply mul_left_cancel₀ (pow_ne_zero 2 prime3.ne_zero)
      linear_combination ht⟩))
  exact ⟨⟨u,v,w⟩,by apply Cb.eq <;> simp [base,times]⟩

lemma offSwap (g : G) (h : e=3*g) (hg : IsCoprime (3:G) (g*f))
    (X : Cb e f) (hn : (3:G)^3 ∣ nm X) : ∃ Y, X=base e f 3*Y := by
  let Q : Cb f e := ⟨X.x,X.z,X.y⟩
  have he : nm Q = nm X := by simp only [Q,nm];ring
  obtain ⟨Y,hY⟩ := offThree g h hg Q (he.symm ▸ hn)
  refine ⟨⟨Y.x,Y.z,Y.y⟩,?_⟩
  have hx := congrArg Cb.x hY
  have hy := congrArg Cb.y hY
  have hz := congrArg Cb.z hY
  apply Cb.eq <;> simp [Q,times,base] at hx hy hz ⊢ <;> assumption

set_option maxHeartbeats 500000 in
lemma loseThree (c k t : G) (V : Cb e f) (divide : ∀ X : Cb e f, (3:G)^3 ∣ nm X → ∃ Y, X=base e f 3*Y)
    (hv : nm V=t^5) (ht : t ≠ 0) (r : Reject c k t V) :
    Reject c k (3*t) V := by
  intro K _ _ φ S a X ha hs he
  have hn := congrArg nm he
  rw [normProduct,normProduct,normPower,normPower,hv] at hn
  have hm (x : G) : nm (base e f x)=x^3 := by
    change nm (⟨x,0,0⟩ : Cb e f) = _
    simp [nm]
  rw [hm,mul_pow,mul_pow] at hn
  have h3 : (3:G)^3 ∣ nm X := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp
    refine ⟨(t^2)^5*nm (obj e f a k),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 5 ht)
    rw [hn];ring
  obtain ⟨Y,hY⟩ := divide X h3
  apply r K φ S a Y ha hs
  have H : base e f (3^5)*(V*Y^5)=base e f (3^5)*(base e f t^5*obj e f a k) := by
    rw [hY,mul_pow,map_mul (base e f),mul_pow] at he
    rw [map_pow];linear_combination he
  have zz (x : G) : base e f x = ⟨x,0,0⟩ := rfl
  rw [zz (3^5)] at H
  apply Cb.eq
  · have hh := congrArg Cb.x H
    simp only [times,zero_mul,add_zero,mul_zero] at hh
    exact mul_left_cancel₀ (pow_ne_zero 5 prime3.ne_zero) hh
  · have hh := congrArg Cb.y H
    simp only [times,zero_mul,add_zero,mul_zero] at hh
    exact mul_left_cancel₀ (pow_ne_zero 5 prime3.ne_zero) hh
  · have hh := congrArg Cb.z H
    simp only [times,zero_mul,add_zero,mul_zero] at hh
    exact mul_left_cancel₀ (pow_ne_zero 5 prime3.ne_zero) hh
end Cb
namespace Cb
variable {e f : G}
lemma rejectLarge (c k d M m u : G) (V Y : Cb e f) (B : ℤ)
    (shape : Shape e f) (hk : k.norm < 40000000000^2) (hk' : k ≠ 0)
    (hd : d ≠ 0) (hc : M ∣ c^20) (hm : M ∣ k) (ho : lost e f M m) (hM : m ∣ M)
    (hc' : IsCoprime d M) (hb : IsCoprime (V*Y^5).x M)
    (hy : M ∣ (V*Y^5).y) (hz : M ∣ (V*Y^5).z)
    (hV : Y.y = 0 → V.y = 0) (hf : fit V d B)
    (boosted : boost V Y d m u) (cut : excluded (m*u) (asVec Y) B) : Reject c k d V := by
  intro K _ _ φ S a X ha hsize he
  have hw : ‖(k:ℂ)‖ < 40000000000 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [sqG]
    exact_mod_cast hk
  have hX := evalSize X V a k d B he hf shape hsize hw
  have hx : lift e f (proj M) (V*X^5) = base _ _ (proj M (d^5 * a)) := by
    rw [he,map_mul,map_pow,liftBase,map_mul (proj M),map_pow,map_mul (base _ _),
      map_pow]
    congr 1
    change (⟨proj M a,proj M (-k),proj M 0⟩ : Cb (proj M e) (proj M f)) = ⟨proj M a,0,0⟩
    rw [map_neg,map_zero,(pzero _ _).mpr hm,neg_zero]
  have hY : lift e f (proj M) (V*Y^5) = base _ _ (proj M (V*Y^5).x) := by
    apply Cb.eq
    · rfl
    · exact (pzero _ _).mpr hy
    · exact (pzero _ _).mpr hz
  have h1 : IsCoprime (d^5*a) M := IsCoprime.mul_left hc'.pow_left
    (ha.pow_right.of_isCoprime_of_dvd_right hc)
  obtain ⟨h2,h3,h4⟩ := cut _ hX (plusLine φ S V X Y _ _ _ _ boosted he (direction ho hM _ _ _ _ _ h1 hb hx hY))
  change X.y=0 at h2
  change X.z=0 at h3
  have ex : X = base e f X.x := Cb.eq rfl h2 h3
  have hh := congrArg Cb.y he
  rw [ex,← map_pow,← map_pow] at hh
  change (V * (⟨X.x^5,0,0⟩ : Cb e f)).y =
    ((⟨d^5,0,0⟩ : Cb e f) * ⟨a,-k,0⟩).y at hh
  have nz : d^5 * -k ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) (neg_ne_zero.mpr hk')
  apply nz
  simp only [times,zero_mul,mul_zero,zero_add,add_zero] at hh
  rw [← hh]
  rcases h4 with h4|h4
  · change X.x=0 at h4
    simp [h4]
  · rw [hV h4,zero_mul]
end Cb
namespace Cb
lemma fromPrime {x : G} (hx : x.norm.natAbs.Prime) : Prime x := by
  apply Irreducible.prime
  refine ⟨fun h => hx.ne_one (Zsqrtd.norm_eq_one_iff.mpr h),?_⟩
  intro a b he
  have h : x.norm.natAbs = a.norm.natAbs*b.norm.natAbs := by rw [he,Zsqrtd.norm_mul,Int.natAbs_mul]
  rw [← Zsqrtd.norm_eq_one_iff,← Zsqrtd.norm_eq_one_iff]
  rcases hx.eq_one_or_self_of_dvd a.norm.natAbs ⟨_,h⟩ with h1|h1
  · exact .inl h1
  · rw [h1] at h
    exact .inr (Nat.eq_of_mul_eq_mul_left hx.pos (by rw [← h,mul_one]))


lemma divCert {x y : G} (h : x ≠ 0 ∧ dv x y) : x ∣ y := dvd_of _ _ h.1 h.2
lemma cpCert {x y : G} (z : G) (h : y ≠ 0 ∧ dv y (z*x-1)) : IsCoprime x y := by
  obtain ⟨t,ht⟩ := divCert h
  exact ⟨z,-t,by linear_combination ht⟩
lemma fixLost {M m e f : G} (a b : G) (ha : M=a) (hb : m=b)
    (h : lost e f a b) : lost e f M m := ha.symm ▸ hb.symm ▸ h

end Cb
namespace Cb
variable {e f : G} {p q : ℕ}
structure Place (p : ℕ) where
  i : ZMod p
  u : ZMod p
  v : ZMod p

def evG (h : Place p) (x : G) : ZMod p := x.re+x.im*h.i
def valP (h : Place p) (X : Cb e f) := evG h X.x + evG h X.y*h.u + evG h X.z*h.v
def fine (e f : G) (h : Place p) :=
  p.Prime ∧ p=5*(p/5)+1 ∧ h.i*h.i = -1 ∧
  h.u*h.u = evG h f*h.v ∧ h.u*h.v = evG h e*evG h f ∧ h.v*h.v = evG h e*h.u
def mark (h : Place p) (X : Cb e f) := (valP h X)^(p/5)

lemma tagEq (h : Place p) (hf : fine e f h) (A : Cb e f) (v : Rep e f)
    (na : valP h A ≠ 0) (ht : evG h (3*v.t) ≠ 0) (he : Arrives A v) :
    mark h A = mark h v.w := by
  let _ : Fact p.Prime := ⟨hf.1⟩
  obtain ⟨_,hp,h1,h2,h3,h4⟩ := hf
  let F : G →+* ZMod p := Zsqrtd.lift (d := -1) ⟨h.i,by rw [h1,Int.cast_neg,Int.cast_one]⟩
  let H := evalAt (e:=e) (f:=f) F h.u h.v h2 h3 h4
  obtain ⟨X,hX⟩ := he
  have hx := congrArg H hX
  rw [map_mul,map_pow,map_mul,map_pow] at hx
  have hs : H (base e f (3*v.t)) = evG h (3*v.t) := by
    change F _ + F 0*h.u + F 0*h.v = F _
    rw [map_zero,zero_mul,zero_mul,add_zero,add_zero]
    rfl
  rw [hs] at hx
  have h0 : H A ≠ 0 := na
  have nn : H X ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 5 ≠ 0),mul_zero] at hx
    exact mul_ne_zero (pow_ne_zero 5 ht) h0 hx.symm
  have key (z : ZMod p) (hn : z ≠ 0) : (z^5)^(p/5)=1 := by
    rw [← pow_mul,show 5*(p/5)=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hn
  change (H A)^(p/5)=(H v.w)^(p/5)
  have E := congrArg (fun z => z^(p/5)) hx
  rw [mul_pow,mul_pow,key _ nn,key _ ht,mul_one,one_mul] at E
  exact E.symm

abbrev apart (l : List (Rep e f)) (s : Place p) (t : Place q) :=
  ∀ i j : Fin (25*width f), mark s (picked l i).w = mark s (picked l j).w →
    mark t (picked l i).w = mark t (picked l j).w → i=j

abbrev tags (l : List (Rep e f)) (s : Place p) :=
  ∀ i : Fin (25*width f), valP s (picked l i).w ≠ 0 ∧ evG s (3*(picked l i).t) ≠ 0
lemma injectTags (l : List (Rep e f)) (s : Place p) (t : Place q)
    (hs : fine e f s) (ht : fine e f t) (us : tags l s) (ut : tags l t) (a : apart l s t)
    (i j : Fin (25*width f)) (h : Arrives (picked l i).w (picked l j)) : i=j :=
  a _ _ (tagEq s hs _ _ (us i).1 (us j).2 h) (tagEq t ht _ _ (ut i).1 (ut j).2 h)

abbrev apartMore {r : ℕ} (l : List (Rep e f)) (s : Place p) (t : Place q) (z : Place r) :=
  ∀ i j : Fin (25*width f), mark s (picked l i).w = mark s (picked l j).w →
    mark t (picked l i).w = mark t (picked l j).w → mark z (picked l i).w = mark z (picked l j).w → i=j
lemma injectMore {r : ℕ} (l : List (Rep e f)) (s : Place p) (t : Place q) (z : Place r)
    (hs : fine e f s) (ht : fine e f t) (hz : fine e f z)
    (us : tags l s) (ut : tags l t) (uz : tags l z) (a : apartMore l s t z)
    (i j : Fin (25*width f)) (h : Arrives (picked l i).w (picked l j)) : i=j :=
  a _ _ (tagEq s hs _ _ (us i).1 (us j).2 h) (tagEq t ht _ _ (ut i).1 (ut j).2 h)
    (tagEq z hz _ _ (uz i).1 (uz j).2 h)
end Cb
namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]
abbrev passesRep (A : Cb e f) (v : Rep e f) :=
  v.t ≠ 0 ∧ nm v.w=v.t^5 ∧ dv v.t (v.inv*quad v.w-1) ∧
  (nm v.d).norm.natAbs.Coprime 9 ∧
  multiple 3 (v.w-A*v.d).x ∧ multiple 3 (v.w-A*v.d).y ∧ multiple 3 (v.w-A*v.d).z

lemma certRep (A : Cb e f) (v : Rep e f) (h : passesRep A v) : Legit A v.w v.t := by
  obtain ⟨ht,hn,hp,hd,hx,hy,hz⟩ := h
  obtain ⟨u,hu⟩ := dvd_of _ _ ht hp
  have hcp : IsCoprime (quad v.w) v.t := ⟨v.inv,-u,by linear_combination hu⟩
  refine ⟨ht,hn,hcp,locFrom (D:=v.d) (cp hd) ?_⟩
  obtain ⟨x,hx⟩ := (mult _ _).mpr hx
  obtain ⟨y,hy⟩ := (mult _ _).mpr hy
  obtain ⟨z,hz⟩ := (mult _ _).mpr hz
  norm_num at hx hy hz
  refine ⟨⟨x,y,z⟩,?_⟩
  rw [show (3:Cb e f)=base e f 3 by rw [map_ofNat]]
  change _ = (⟨3,0,0⟩ : Cb e f)*⟨x,y,z⟩
  apply Cb.eq <;> simp only [times,zero_mul,mul_zero,add_zero] <;> assumption

abbrev prepared (A : Cb e f) (c k : G) (v : Rep e f) :=
  passesRep A v ∧ ready left c k (3*v.t) e f ∧ ready right c k (3*v.t) e f

def Exits (A : Cb e f) (c k : G) := ∃ (a b : G), IsCoprime a c ∧ a^3+b^5=c^17 ∧
    ‖(a:ℂ)‖ < 14900000000000000 ∧ Legit A (obj e f a k) (-b)

lemma selectedRep (φ : Cb e f →+* 𝓞 K) (S : Setup φ) (a b c k d : G) (V : Cb e f) (ha : IsCoprime a c)
    (he : a^3+b^5=c^17) (hsz : ‖(a:ℂ)‖ < 14900000000000000)
    (h1 : ready left c k d e f) (h2 : ready right c k d e f)
    (h : (test left c k V && test right c k V) = true → Reject c k d V)
    (hx : ∃ X : Cb e f, V*X^5 = base e f d^5*obj e f a k) : False := by
  obtain ⟨X,hX⟩ := hx
  have hl := select left a b c k d V X h1 ha he hX
  have hr := select right a b c k d V X h2 ha he hX
  exact h (Bool.and_eq_true_iff.mpr ⟨hl,hr⟩) K φ S a X ha hsz hX

lemma noExit (φ : Cb e f →+* 𝓞 K) (S : Setup φ) (A : Cb e f) (c k : G)
    (l : List (Rep e f)) (L : List ℕ)
    (sep : ∀ i j, Arrives (picked l i).w (picked l j) → i=j)
    (r : ∀ i, prepared A c k (picked l i))
    (j : ∀ i : Fin (25*width f), (test left c k (picked l i).w && test right c k (picked l i).w) = true →
      i.val ∈ L)
    (h : ∀ i : Fin (25*width f), i.val ∈ L → Reject c k (3*(picked l i).t) (picked l i).w) :
    ¬ Exits A c k := by
  rintro ⟨a,b,ha,he,hsz,v⟩
  obtain ⟨i,hv⟩ := matchRep φ S v l (fun i => certRep A (picked l i) (r i).1) sep
  exact selectedRep φ S a b c k (3*(picked l i).t) (picked l i).w ha he hsz (r i).2.1 (r i).2.2 (fun ht => h i (j i ht)) hv

lemma splitCase (c h r : G) (hc : c^2 = e*f^2*h^3) (hn : c.norm.natAbs ≤ 8362)
    (hr : multiple 3 (c^17-r^3))
    (normal : ¬Exits (1:Cb e f) c (c^5*h))
    (other : (3:G) ∣ c ∨ ¬multiple 9 (c^17-r^3) ∨
      ¬Exits (obj e f r (c^5*h)) c (c^5*h)) : ¬ bad c := by
  rintro ⟨a,b,hb,hb',ha,hbc,eq⟩
  have nz : b ≠ 0 := by intro he; simp [he] at hb
  have ab : IsCoprime a b := by
    apply (IsCoprime.pow_right_iff (by decide : 0 < 5)).mp
    have ht : IsCoprime a (c^17) := ha.pow_right
    rw [← eq,add_comm,show a^3=a*a^2 by ring] at ht
    exact ht.of_add_mul_left_right
  let W := obj e f a (c^5*h)
  have norm : nm W = (-b)^5 := by rw [show (-b)^5= -(b^5) by ring];exact factor _ _ _ _ hc eq
  have cop : IsCoprime (quad W) (-b) := by
    simp only [quad,W,obj,mul_zero,sub_zero]
    exact ab.pow_left.neg_right
  have sz := (height _ _ _ hb' hn eq).1
  by_cases h3 : (3:G) ∣ b
  · rcases other with h0 | h0 | h0
    · exact prime3.not_isUnit (hbc.isUnit_of_dvd' h3 h0)
    · exact (prime3.coprime_iff_not_dvd.mp (skip3 _ _ _ _ eq hr h0).symm) h3
    · refine h0 ⟨a,b,ha,eq,sz,neg_ne_zero.mpr nz,norm,cop,?_⟩
      obtain ⟨z,hz⟩ := mod3 _ _ _ _ eq h3 hr
      apply locFrom (D:=1)
      · simp [nm,z1]
        exact ⟨1,0,by simp⟩
      · rw [mul_one,hz]
        refine ⟨base e f z,?_⟩
        rw [show (3:Cb e f)=base e f 3 by rw [map_ofNat],← map_mul]
        have hs (x : G) : base e f x = ⟨x,0,0⟩ := rfl
        apply Cb.eq <;> simp [sub_eq_add_neg,obj,plus,opp,hs]
  · refine normal ⟨a,b,ha,eq,sz,neg_ne_zero.mpr nz,norm,cop,locOne ?_⟩
    change IsCoprime (nm W) 3
    rw [norm]
    exact (prime3.coprime_iff_not_dvd.mpr h3).symm.neg_left.pow_left
end Cb
namespace Cb
lemma inertSF {e : G} (p : ℕ) (u : G) (hp : p.Prime) (h : p % 4 = 3)
    (hu : u.norm.natAbs=1) (he : e=(p:G)*u) : Squarefree e := by
  have : Fact p.Prime := ⟨hp⟩
  have ht := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h
  have hv := Zsqrtd.norm_eq_one_iff.mp hu
  exact (Associated.prime (show Associated (p:G) e from ⟨hv.unit,he.symm⟩) ht).squarefree
end Cb
end ST
