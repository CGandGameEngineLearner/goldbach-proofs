import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup055
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup050
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup039

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveRow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
variable {z k l p m n X d e : ℕ} {μ : Mass} {R : ℕ → ℝ} {u : Bool} {B : ℝ} {r : Row}

def indices (D : ℕ) := (Icc 1 D).filter fun d => (2:ℕ).Coprime d
def combine (m D : ℕ) (w : ℕ → ℝ) :=
  ∑ d∈indices D,w d • part (m*d)

def residual (μ : Mass) (B : ℝ) (d : ℕ) :=
  μ (part d) - (1/(d.totient:ℝ))/B

theorem expand (m D : ℕ) (w : ℕ → ℝ) (q : ℕ)
    (hc : ∀ d, w d≠0 → m.Coprime d) :
    combine m D w q = if m∣q+2 then realShift D w q else 0 := by
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,part,ind,realShift,indices,
    sum_filter,mul_ite,mul_one,mul_zero]
  split
  · next h =>
    apply sum_congr rfl
    intro d _
    by_cases hw : w d=0
    · simp [hw]
    have hh : m*d∣q+2 ↔ d∣q+2 :=
      ⟨fun h => (dvd_mul_left ..).trans h,(hc d hw).mul_dvd_of_dvd_of_dvd h⟩
    simp [hh,ite_and]
  · next h =>
    exact sum_eq_zero fun d _ => by simp [show ¬m*d∣q+2 from fun hh =>
      h ((dvd_mul_right ..).trans hh)]

theorem expand_one (D : ℕ) (w : ℕ → ℝ) : combine 1 D w = realShift D w := by
  funext q
  simp [expand _ _ _ _ (fun d _ => Nat.coprime_one_left d)]

theorem combine_mean (μ : Mass) (B : ℝ) (m D : ℕ) (w : ℕ → ℝ)
    (hc : ∀ d,w d≠0 → m.Coprime d) :
    μ (combine m D w) = realMean D w / (m.totient:ℝ) / B +
      ∑ d∈indices D,w d*residual μ B (m*d) := by
  rw [combine,map_sum,realMean,sum_div,sum_div,indices,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [map_smul,smul_eq_mul,residual]
  by_cases hw : w d=0
  · simp [hw]
  rw [Nat.totient_mul (hc _ hw),Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem shift_mean (μ : Mass) (B : ℝ) (D : ℕ) (w : ℕ → ℝ) :
    μ (realShift D w) - realMean D w / B =
    ∑ d∈indices D,w d*residual μ B d := by
  rw [←expand_one,combine_mean μ B 1 D w (fun d _ => Nat.coprime_one_left d)]
  simp

theorem free_coprime (hf : Free m r.stop) (d : ℕ) (h : coefficients r u z d≠0) :
    m.Coprime d := by
  by_contra ht
  obtain ⟨p,hp,hm,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp ht
  exact (coeff_prime r u h hp hd).2.not_ge (hf p hp hm)

theorem compare_shift (hm : Monotone μ) (hz : 2≤z) (hd : 2≤r.D) (hk : r.stop≤r.D)
    (hf : Free m r.stop) (u : Bool) :
    sg u * total μ z m r.stop ≤ sg u * μ (combine m r.D (coefficients r u z)) := by
  have hh : (combine m r.D (coefficients r false z)) ≤ gate z m r.stop ∧
      gate z m r.stop ≤ combine m r.D (coefficients r true z) := by
    have hq (q : ℕ) : combine m r.D (coefficients r false z) q ≤ gate z m r.stop q ∧
        gate z m r.stop q ≤ combine m r.D (coefficients r true z) q := by
      rw [expand _ _ _ _ (free_coprime hf),expand _ _ _ _ (free_coprime hf)]
      by_cases h : m∣q+2
      · simp only [gate,h,true_and,↓reduceIte]
        exact r.shift_bounds hz hd hk q
      simp [gate,h,ind]
    exact ⟨fun q => (hq q).1, fun q => (hq q).2⟩
  cases u
  · simpa [total] using hm hh.1
  simpa [total] using hm hh.2


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SievePay
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
variable {z k l p m n X d e : ℕ} {μ : Mass} {R : ℕ → ℝ} {u : Bool} {B : ℝ} {r : Row}

def Paid (μ : Mass) (B : ℝ) (R : ℕ → ℝ) (X z m : ℕ) (r : Row) (u : Bool) :=
  ∀ d, coefficients r u z d≠0 → m*d≤X ∧ |residual μ B (m*d)|≤R (m*d)

theorem row_cost (hm : 0< m) (hr : ∀ j,0≤R j) (h : Paid μ B R X z m r u) :
    |∑ d∈indices r.D,coefficients r u z d * residual μ B (m*d)| ≤ loss X R 0 m := by
  let U := (indices r.D).filter (fun d => coefficients r u z d≠0)
  have he : (∑ d∈U,coefficients r u z d * residual μ B (m*d)) =
      (∑ d∈indices r.D,coefficients r u z d * residual μ B (m*d)) := by
    apply sum_subset (filter_subset ..)
    intro d hd hh
    rw [show coefficients r u z d=0 from by_contra fun h => hh (mem_filter.mpr ⟨hd,h⟩),zero_mul]
  rw [←he,loss,pow_zero,one_mul,rowSum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ d∈U,R (m*d) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (coeff_small ..)).trans (h d (mem_filter.mp hd).2).2
    _ = ∑ j∈U.image (m*·),R j :=
      (sum_image (f:=R) (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hm he)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hr j)
      intro j hj
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
      have hd' := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hd',(h d (mem_filter.mp hd).2).1⟩,
        dvd_mul_right ..⟩

theorem value_direct (hμ : Monotone μ) (hm : 0< m) (hz : 2≤z) (hd : 2≤r.D)
    (hk : r.stop≤r.D) (hf : Free m r.stop) (hr : ∀ j,0≤R j)
    (hp : Paid μ B R X z m r u) :
    value μ X z R u 0 m r.stop ≤ sg u * r.mean u z / B := by
  have hh := compare_shift hμ hz hd hk hf u
  rw [combine_mean _ B _ _ _ (free_coprime hf),
    coeff_mean _ _ hz,mul_add] at hh
  have he := row_cost hm hr hp
  have hq : sg u * (∑ d∈indices r.D,coefficients r u z d * residual μ B (m*d)) ≤
      loss X R 0 m := by
    cases u
    · rw [sgf,neg_one_mul]
      exact neg_le.mpr (abs_le.mp he).1
    rw [sgt,one_mul]
    exact (abs_le.mp he).2
  have hm' : 0<(m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  refine (mul_le_mul_of_nonneg_left (show sg u*total μ z m r.stop - loss X R 0 m ≤
    sg u*(r.mean u z/(m.totient:ℝ)/B) by linarith only [hh,hq]) hm'.le).trans_eq ?_
  field_simp


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SieveLedger
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve 
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP Mellin
open Jet
variable {ι : Type*} {s : Scale ι} {X Z m k : ι → ℕ} {μ : ι → Mass}
    {R : ι → ℕ → ℝ} {x y a t r : ℝ} {u : Bool}

structure Ledger (s : Scale ι) (X Z : ι → ℕ) (μ : ι → Mass) (R : ι → ℕ → ℝ) : Prop where
  ultra : s.Ultra
  zbig : Tendsto Z s.l atTop
  zrate : Count s Z 0
  mono : ∀ᶠ i in s.l,Monotone (μ i)
  pos : ∀ᶠ i in s.l,∀ j,0≤R i j
  small : Tendsto (fun i => loss (X i) (R i) 7 1) s.l (𝓝 0)
  paid : ∀ {m k : ι → ℕ} {t x y r : ℝ} {u : Bool},
    Frame s m k t x → Fits s m t y → 1/100≤y → x≤y → valid u r → t+r*x=mid-y/2 →
    ∀ᶠ i in s.l, Paid (μ i) (normal (s.X i) (Z i)) (R i) (X i) (Z i) (m i)
      (scheme (k i) r) u

def account (μ : ι → Mass) (X Z : ι → ℕ) (R : ι → ℕ → ℝ) : Values ι :=
  fun i => value (μ i) (X i) (Z i) (R i)

theorem Ledger.book (h : Ledger s X Z μ R) : Book s (account μ X Z R) := by
  refine ⟨h.ultra,?_,?_,?_,?_⟩
  · exact fun hd => h.pos.mono fun _ hi _ _ _ => value_inc hi hd
  · exact h.mono.mono fun _ hi _ _ _ _ he => value_mono hi he
  · intro m k t x y r u hf hm hy hx hr he
    refine (signed_mean h.zbig h.zrate hf.stop hf.xpos hr).le ?_
    filter_upwards [h.mono,h.pos,h.zbig.eventually_ge_atTop 2,hf.mark.pos,
      (diverge hf.stop hf.xpos).eventually_ge_atTop 2,hf.free,h.paid hf hm hy hx hr he]
      with i h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hi := lower_tier (by omega : 1≤k i) (by linarith [hr.1] : 1≤r)
    exact value_direct (r:=scheme (k i) r) (μ:=μ i) (R:=R i) (m:=m i) (z:=Z i) (X:=X i)
      (B:=normal (s.X i) (Z i)) (u:=u) h₁ h₄ h₃ (h₅.trans hi) hi h₆ h₂ h₇
  · intro m k l t x y hf hl hy he u d
    filter_upwards [h.zrate.lt hl hy,hf.free,he,h.pos] with i hz h₁ h₂ h₃
    exact value_remove hz h₁ h₂ h₃ (μ i) (X i) d u

def rawScore (s : Scale ι) (Z : ι → ℕ) (i : ι) :=
  score (Z i) (endpoint s left i) (endpoint s edge i)

theorem Ledger.profit (h : Ledger s X Z μ R) :
    ∀ᶠ i in s.l,16869/10000 < μ i (rawScore s Z i) := by
  filter_upwards [h.pos,h.book.margin,h.small.eventually (gt_mem_nhds
    (show (0:ℝ)<1/10000 by norm_num))] with i hp hh he
  have hi := value_score hp (μ i) (X i) (Z i) (endpoint s left i) (endpoint s edge i)
  change -μ i (rawScore s Z i) ≤ sumCost s (account μ X Z R) left edge i +
    account μ X Z R i false 0 1 (endpoint s left i) + loss (X i) (R i) 7 1 at hi
  change loss (X i) (R i) 7 1 < 1/10000 at he
  linarith only [hh,hi,he]

def rawGate (s : Scale ι) (Z : ι → ℕ) (i : ι) :=
  gate (Z i) 1 (endpoint s left i)

theorem Ledger.ceiling (h : Ledger s X Z μ R) :
    ∀ᶠ i in s.l, μ i (rawGate s Z i)<7 := by
  have hh := h.book.seed (one_frame s) (by norm_num [border])
    (by norm_num [left,mid]) true 7
  unfold Result at hh
  filter_upwards [hh (13/2) (by norm_num [mid,Jet.top]),
    h.small.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i hi he
  change loss (X i) (R i) 7 1 < 1/2 at he
  simp only [line,account,value,Nat.totient_one,Nat.cast_one,sgt,one_mul,total] at hi
  unfold rawGate
  linarith only [hi,he]


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectLevel
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Rect

variable {ι : Type*} {s : Scale ι} {D : ι → Domain} {V : ι → Finset ℕ} {N G : ι → ℕ}
  {Q : ι → Factors} {σ : Bool} {A P : ι → ℝ} {b d u ξ : ℝ}

structure Level (s : Scale ι) (V : ι → Finset ℕ) (d : ℝ) : Prop where
  limits : ∃ L H : ι → ℕ, Count s L d ∧ Count s H d ∧
    ∀ᶠ i in s.l,V i ⊆ Icc (L i) (H i)
  low : 1/3≤d
  high : d<1/2

theorem Level.plain (hv : Level s V d) (ho : ∀ᶠ i in s.l, ∀ j∈V i,j.Coprime 2) :
    ∃ Q : ι → Factors, Plain s V Q d := by
  obtain ⟨L,H,hL,hH,ht⟩ := hv.limits
  let Q : ι → Factors := fun i => ⟨id,fun _ => 1,max 1 (L i),H i,1,1,
    lt_of_lt_of_le Nat.one_pos (le_max_left ..),Nat.one_pos⟩
  have hc : Count s (fun i => (Q i).lo) d :=
    hL.equiv (hL.pos.mono fun _ h => (max_eq_right h).symm)
  refine ⟨Q,⟨?_,hc,hH,s.c 1,s.c 1⟩,Eventually.of_forall (fun _ => ⟨rfl,rfl⟩)⟩
  filter_upwards [ht,ho,hL.pos] with i h hh hl
  exact ⟨fun _ _ => mul_one _,fun j hj => by simpa only [Q,id_eq,max_eq_right (show 1≤L i from hl)] using h hj,
    fun _ _ => mem_Icc.mpr ⟨le_rfl,le_rfl⟩,hh⟩

theorem Level.direct (hv : Level s V d) (hw : Work s D V false N A P b u)
    (hb : 0≤b) (he : b<1/2) (hu : 0<u) (hg : Count s G 0) :
    Direct s D V G N A P := by
  obtain ⟨Q,hq⟩ := hv.plain hw.odd
  exact hw.direct hq hv.low hv.high hb he hu hg

theorem Level.middle (hv : Level s V d) (hw : Work s D V σ N A P b u)
    (hb : d<b) (he : b≤1/2) (hu : (1/2-d)/2<u) :
    Goal s D V σ N A P := by
  obtain ⟨Q,hq⟩ := hv.plain hw.odd
  exact hw.balanced hq hv.low hb he hu

end Rect

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.RectPeriod
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Rect

variable {d : Domain} {V : Finset ℕ} {q : Factors} {σ : Bool}
  {X h A P B : ℝ} {m n r s j : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w : ℕ → ℕ → ℕ → ℂ}

def Strong (d : Domain) (V : Finset ℕ) (σ : Bool) (e : ℕ)
    (X h A P B : ℝ) :=
  ∀ (F : Finset ℤ) (a : ℤ → ℂ) (z : ℕ → ℂ) (w : ℕ → ℕ → ℕ → ℂ),
    (∀ m,‖z m‖≤1) → (∀ m n j k,w (m+e*k) n j=w m n j) →
    (∀ m n j,j∈V → ‖w m n j‖≤1) → band F h → Budget F A P a →
    ‖sum d V σ F a X (fun m n j => z m*w m n j)‖≤B

theorem II.strong {e : ℕ} (hi : II d V σ X h A P B) (he : 0<e) :
    Strong d V σ e X h A P (e*B) := by
  intro F a z w hz hp hw hb ha
  let u := fun c m => if m % e=c then z m else (0:ℂ)
  let f := fun c => sum d V σ F a X (fun m n j => u c m*w c n j)
  have ht : sum d V σ F a X (fun m n j => z m*w m n j) = ∑ c∈range e,f c := by
    unfold f sum
    rw [sum_comm (s:=range e)]
    refine sum_congr rfl (fun p _ => ?_)
    have hx := hp (p.1 % e) p.2.1 p.2.2 (p.1/e)
    rw [Nat.mod_add_div] at hx
    simp [u,ite_mul,mem_range,Nat.mod_lt _ he,hx]
  rw [ht]
  apply (norm_sum_le ..).trans
  rw [←nsmul_eq_mul,←card_range e,←sum_const,card_range]
  apply sum_le_sum
  intro c _
  exact hi F a (u c) (w c) (by intro m;unfold u;split;exact hz _;simp) (hw c) hb ha

variable {ι : Type*} {s : Scale ι} {D : ι → Domain} {V : ι → Finset ℕ} {N G : ι → ℕ}
  {Q : ι → Factors} {σ : Bool} {A P : ι → ℝ} {b d u ξ : ℝ}

theorem Goal.strong (h : Goal s D V σ N A P) (hg : Count s G 0) :
    Economy s fun i => Strong (D i) (V i) σ (G i) (s.X i) (mesh (N i)) (A i) (P i) := by
  obtain ⟨b,B,hb,hB,ht⟩ := h
  refine ⟨_,_,by simpa using hb,hg.rate.mul hB,?_⟩
  filter_upwards [ht,hg.pos] with i hi hg using II.strong hi hg

end Rect

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartForm
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
open Mellin

structure Chart where
  p : Pick
  V : Finset ℕ
  σ : Bool
  w : ℕ → ℝ
  Y : ℝ
  N : ℕ
  P : ℝ

namespace Chart
open Mellin
variable {c : Chart} {d : Rect.Domain} {m n j : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z : ℕ → ℂ} {L B R : ℝ}

def coeff (c : Chart) (x : ℕ) := Prime.seen c.V (rowAt c.p c.σ c.w) x

def term (c : Chart) (F : Finset ℤ) (a : ℤ → ℂ) (x : ℕ) :=
  c.coeff x * Mellin.test F a c.Y x

def Has (c : Chart) (B : ℝ) (G : (ℕ → ℂ) → ℂ) :=
  ∀ (F : Finset ℤ) (a : ℤ → ℂ), band F (Rect.mesh c.N) → Budget F 4 c.P a →
    ‖G (c.term F a)‖≤B

def field (d : Rect.Domain) (z w : ℕ → ℂ) (g : ℕ → ℂ) :=
  ∑ m∈d.rows,∑ n∈d.cols,z m*w n*g (m*n)

def inside (c : Chart) (w : ℕ → ℂ) (m n j : ℕ) :=
  if ((m*n:ℕ):ZMod c.p.r)=c.p.a then w n * (c.w j:ℂ) else 0

structure Sound (c : Chart) : Prop where
  ok : ∀ j∈c.V,clear c.p j
  wt : ∀ j∈c.V,‖(c.w j:ℂ)‖≤2

theorem inside_period (c : Chart) (w : ℕ → ℂ) (m n j k : ℕ) :
    inside c w (m+c.p.r*k) n j = inside c w m n j := by
  have he : (c.p.r:ZMod c.p.r)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (dvd_refl _)
  simp [inside,he]

theorem side_iff {σ : Bool} (h : σ=true → 2≤n) :
    (n:ZMod j)=shift σ j ↔ j∣Rect.side σ n := by
  cases σ
  · simp only [shift,Rect.side,Bool.false_eq_true,ite_false]
    rw [eq_neg_iff_add_eq_zero,←ZMod.natCast_eq_zero_iff]
    simp
  · simp only [shift,Rect.side,ite_true]
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (h rfl),sub_eq_zero]
    norm_num

theorem shape (hc : Sound c) (hd : Rect.Fit d c.σ c.Y)
    (F : Finset ℤ) (a : ℤ → ℂ) (z w : ℕ → ℂ) :
    field d z w (c.term F a) =
      Rect.sum d c.V c.σ F a c.Y (fun m n j => z m * c.inside w m n j) := by
  rw [Rect.sum_eq]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  have ht : c.σ=true → 2≤ m*n := fun he =>
    (Nat.le_of_lt (hd.deep he)).trans (((mem_Icc.mp hn).1).trans
      (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1)))
  simp only [term,coeff,Prime.seen,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [inside,hit _ _ (hc.ok j hj),value _ _ (hc.ok j hj),side_iff ht]
  split_ifs <;> first | solve | ring1 | grind
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartBound
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
open Mellin
variable {c : Chart} {d : Rect.Domain} {m n j : ℕ} {F : Finset ℤ} {a : ℤ → ℂ}
  {w z : ℕ → ℂ} {L B R : ℝ}

theorem inside_norm (hc : c.Sound) (hw : ∀ n,‖w n‖≤R) (hr : 0<R)
    (m n j : ℕ) (hj : j∈c.V) : ‖c.inside w m n j‖≤R*2 := by
  unfold inside
  split
  · rw [norm_mul]
    exact mul_le_mul (hw n) (hc.wt _ hj) (norm_nonneg _) hr.le
  · simp [hr.le]

theorem scaled {e : ℕ → ℕ → ℕ → ℂ} (hL : 0<L) (hR : 0<R)
    (d : Rect.Domain) (c : Chart) (F : Finset ℤ) (a : ℤ → ℂ) (z : ℕ → ℂ)
    (he : ‖Rect.sum d c.V c.σ F a c.Y (fun m n j =>
      z m/(L:ℂ) * (e m n j/(R:ℂ)))‖ ≤ B) :
    ‖Rect.sum d c.V c.σ F a c.Y (fun m n j => z m*e m n j)‖ ≤ L*R*B := by
  have ht : Rect.sum d c.V c.σ F a c.Y (fun m n j => z m*e m n j) =
      (L:ℂ)*R*Rect.sum d c.V c.σ F a c.Y (fun m n j =>
      z m/(L:ℂ) * (e m n j/(R:ℂ))) := by
    have hl : (L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hr : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
    unfold Rect.sum
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by field_simp
  rw [ht,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hL,abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left he (mul_pos hL hR).le

theorem normalized {z : ℂ} (hL : 0<L) (h : ‖z‖≤L) : ‖z/(L:ℂ)‖ ≤ 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
  exact div_le_one_of_le₀ h hL.le

theorem two (hc : Sound c) (hd : Rect.Fit d c.σ c.Y)
    (hz : ∀ m,‖z m‖≤L) (hw : ∀ n,‖w n‖≤R) (hL : 0<L) (hR : 0<R)
    (h : Rect.Strong d c.V c.σ c.p.r c.Y (Rect.mesh c.N) 4 c.P B) :
    c.Has (L*(R*2)*B) (field d z w) := by
  intro F a hb ha
  rw [shape hc hd]
  exact scaled hL (by positivity) d c F a z (h F a _ _
    (fun m => normalized hL (hz m))
    (fun m n j k => congrArg (· / ((R*2:ℝ):ℂ)) (inside_period c w m n j k))
    (fun m n j hj => normalized (by positivity) (inside_norm hc hw hR _ _ _ hj)) hb ha)

theorem one (hc : Sound c) (hd : Rect.Fit d c.σ c.Y) (hp : c.σ=false)
    (hw : ∀ n,‖w n‖≤R) (hR : 0<R)
    (h : Rect.I d c.V c.p.r c.Y (Rect.mesh c.N) 4 c.P B) :
    c.Has (R*2*B) (field d (fun _ => 1) w) := by
  intro F a hb ha
  rw [shape hc hd,←one_mul (R*2)]
  refine scaled one_pos (by positivity) d c F a (fun _ => 1) ?_
  simp only [Complex.ofReal_one,div_one,one_mul,hp]
  exact h F a _ (fun m n j k => congrArg (· / ((R*2:ℝ):ℂ)) (inside_period c w m n j k))
    (fun m n j hj => normalized (by positivity) (inside_norm hc hw hR _ _ _ hj)) hb ha
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartLive
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
open Mellin
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}

structure Live (s : Scale ι) (c : ι → Chart) (σ : Bool) (d u : ℝ) : Prop where
  freq : Count s (fun i => (c i).N) (1/3)
  peak : Rate s (fun i => (c i).P) (-u)
  period : Count s (fun i => (c i).p.r) 0
  eq : ∀ i,(c i).Y=s.X i
  sign : ∀ i,(c i).σ=σ
  sound : ∀ᶠ i in s.l, (c i).Sound
  level : Rect.Level s (fun i => (c i).V) d
  small : (1/2-d)/2<u

structure Shape (s : Scale ι) (D : ι → Rect.Domain) (σ : Bool) (b : ℝ) : Prop where
  left : Count s (fun i => (D i).H/2) (1-b)
  right : Count s (fun i => (D i).M) (1-b)
  lo : Count s (fun i => (D i).L) b
  hi : Count s (fun i => (D i).U) b
  fit : ∀ᶠ i in s.l, Rect.Fit (D i) σ (s.X i)

def Cheap (s : Scale ι) (w : ι → ℕ → ℂ) :=
    ∃ R : ι → ℝ,Rate s R 0 ∧ ∀ᶠ i in s.l,∀ n,‖w i n‖≤R i

def Power (s : Scale ι) (c : ι → Chart) (G : ι → (ℕ → ℂ) → ℂ) :=
  Economy s fun i B => (c i).Has B (G i)

def Tests (s : Scale ι) (c : ι → Chart) (D : ι → Rect.Domain) (σ : Bool) :=
  Rect.Goal s D (fun i => (c i).V) σ (fun i => (c i).N) (fun _ => 4)
    (fun i => (c i).P)

def Gap (s : Scale ι) (c : ι → Chart) (σ : Bool) (d : ℝ) :=
  ∀ (D : ι → Rect.Domain) (b : ℝ),1/3≤b → b≤d → Shape s D σ b → Tests s c D σ

theorem Live.work (h : Live s c σ d u) (ht : Shape s D σ b) :
    Rect.Work s D (fun i => (c i).V) σ (fun i => (c i).N) (fun _ => 4)
      (fun i => (c i).P) b u := by
  refine ⟨ht.left,ht.right,ht.lo,ht.hi,ht.fit,?_,h.freq,s.fixed (by norm_num),h.peak⟩
  exact h.sound.mono fun i hi j hj => (hi.ok j hj).2.1.symm

theorem Live.test (h : Live s c σ d u) (ht : Shape s D σ b)
    (hb : 1/3≤b) (he : b≤1/2) (hg : Gap s c σ d) :
    Tests s c D σ := by
  rcases le_or_gt b d with hl|hl
  · exact hg D b hb hl ht
  · exact h.level.middle (h.work ht) hl he h.small

theorem Live.single (h : Live s c false d u) (ht : Shape s D false b)
    (hb : 0≤b) (he : b<1/2) (hw : Cheap s w) :
    Power s c fun i => field (D i) (fun _ => 1) (w i) := by
  obtain ⟨R,hr,hw⟩ := hw
  obtain ⟨a,B,ha,hB,hh⟩ := h.level.direct (h.work ht) hb he
    (by linarith [h.level.high,h.small]) h.period
  have hh' := (hr.mul (s.fixed (show (0:ℝ)<2 by norm_num))).mul hB
  refine ⟨_,_,by simpa using ha,hh',?_⟩
  filter_upwards [hw,hr.pos,h.sound,ht.fit,hh] with i hw hr hc ht hh
  apply one hc _ (h.sign i) hw hr
  · rw [h.eq i];exact hh
  · rwa [h.sign i,h.eq i]

theorem Live.double (h : Live s c σ d u) (ht : Shape s D σ b) (hts : Tests s c D σ)
    (hz : Cheap s z) (hw : Cheap s w) :
    Power s c fun i => field (D i) (z i) (w i) := by
  obtain ⟨L,hl,hz⟩ := hz
  obtain ⟨R,hr,hw⟩ := hw
  obtain ⟨a,B,ha,hB,hh⟩ := Rect.Goal.strong hts h.period
  have hh' := (hl.mul (hr.mul (s.fixed (show (0:ℝ)<2 by norm_num)))).mul hB
  refine ⟨_,_,by simpa using ha,hh',?_⟩
  filter_upwards [hz,hl.pos,hw,hr.pos,h.sound,ht.fit,hh] with i hz hl hw hr hc ht hh
  apply two hc _ hz hw hl hr
  · rw [h.sign i,h.eq i];exact hh
  · rwa [h.sign i,h.eq i]
end Chart
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartBuild
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
open Mellin Real Topology
variable {ι : Type*} {s : Scale ι} {X H D Z q : ι → ℕ}
  {A R L B : ι → ℝ} {b d u : ℝ}
variable {W : ι → ℕ → ℝ} {P : ι → Pick} {v : ι → Weight} {j : ℕ} {σ : Bool}
variable {α : Type*} {U : ι → Finset α} {n : ι → α → ℕ} {f : ι → α → ℂ}
  {M : ι → ℝ}
variable {J N : ι → ℕ} {Q : ι → ℝ}

def chart (X D : ℕ) (P : Pick) (W : ℕ → ℝ) (σ : Bool) (J N : ℕ) (C : ℝ) :
    Chart := ⟨P,group D W J,σ,W,loc X,N,C⟩

def peak (d : ℝ) := 3/4*(1/2-d)
theorem peak_bounds (hd : d≤d0) :
    0<peak d ∧ peak d+d<1/2 ∧ (1/2-d)/2<peak d := by
  have := d0_small
  unfold peak
  constructor
  · linarith
  constructor <;> linarith

theorem ScaleData.loc_rate (h : ScaleData s X H Z D) : Rate s (fun i => loc (X i)) 1 := by
  exact (h.n.rate.div (s.fixed (by norm_num : (0:ℝ)<24))).adjust (sub_zero _)

theorem Allowed.period (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W) :
    Count s (fun i => (P i).r) 0 := by
  refine (s.c 1).rate.squeeze h.aux.rate ?_ ?_
  · exact Eventually.of_forall fun i => Nat.cast_le.mpr (P i).pos
  · exact ha.mono fun i hi => Nat.cast_le.mpr hi.ok.2.1

theorem Chosen.chart_sound {x z e : ℕ} {p : Pick} {w : ℕ → ℝ}
    (h : Chosen p x z e w) (σ : Bool) (J N : ℕ) (C : ℝ) :
    (chart x e p w σ J N C).Sound := by
  refine ⟨fun _ hj => h.clearAt (group_sub J hj),?_⟩
  intro j hj
  have hw := h.wt σ (group_sub J hj)
  rw [value _ _ (h.clearAt (group_sub J hj))] at hw
  exact hw

theorem group_level (hj : Count s (fun i => 2^(J i)) d) (h₁ : 1/3≤d) (h₂ : d≤d0) :
    Rect.Level s (fun i => group (D i) (W i) (J i)) d := by
  refine ⟨⟨_,_,hj,(hj.mul (s.c 2)).adjust (add_zero _),?_⟩,h₁,h₂.trans_lt d0_small⟩
  exact Eventually.of_forall fun i j hj => mem_Icc.mpr ⟨(group_bounds hj).1,(group_bounds hj).2.le⟩

def series (U : Finset α) (n : α → ℕ) (f : α → ℂ) (g : ℕ → ℂ) :=
  ∑ j∈U,g (n j)*f j

theorem chart_short (h : ScaleData s X H Z D) (ha : Allowed s X Z D P W)
    (ht : ∀ (J N : ι → ℕ) (d : ℝ), Count s N (1/3) →
      (∀ᶠ i in s.l,J i∈bins (D i)) → Count s (fun i => 2^(J i)) d →
      1/3≤d → d≤d0 →
      ∀ {t : Scale ι},t.l=s.l → (∀ i,t.X i=loc (X i)) →
      let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-peak d))
      Chart.Live t c σ d (peak d) → Chart.Power t c (fun i => series (U i) (n i) (f i))) :
    Short s X D P W σ U n f := by
  intro J N d hn hb hj h₁ h₂
  have hy := h.loc_rate
  let t : Scale ι := ⟨s.l,fun i => loc (X i),hy.grow zero_lt_one⟩
  let c := fun i => chart (X i) (D i) (P i) (W i) σ (J i) (N i) (s.X i ^ (-peak d))
  have hc : Chart.Live t c σ d (peak d) := by
    refine ⟨hn.rate.change hy,(s.rpower _).change hy,(ha.period h).rate.change hy,
      fun _ => rfl,fun _ => rfl,?_,group_level (hj.rate.change hy) h₁ h₂,(peak_bounds h₂).2.2⟩
    exact ha.mono fun i hi => hi.chart_sound _ _ _ _
  obtain ⟨b,B,hb',hB,ht'⟩ := ht J N d hn hb hj h₁ h₂ (t:=t) rfl (fun _ => rfl) hc
  refine ⟨_,(peak_bounds h₂).1,(peak_bounds h₂).2.1,b,B,hb',Rate.recover hy hB,?_⟩
  filter_upwards [show ∀ᶠ i in s.l,(c i).Has (B i) (series (U i) (n i) (f i)) from ht']
    with i hi F a hf hw
  apply le_trans (le_of_eq ?_) (hi F a hf hw)
  congr 1
  apply sum_congr rfl
  intro j _
  exact mul_right_comm _ _ _
end Local
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ChartPort
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

namespace Local
open FareyBrun
namespace Chart
open Mellin
variable {ι : Type*} {s : Scale ι} {c : ι → Chart} {D : ι → Rect.Domain}
  {b d u : ℝ} {σ : Bool} {z w : ι → ℕ → ℂ} {G : ι → (ℕ → ℂ) → ℂ}
open Real

def port (l t r v : ℝ) : Rect.Domain := ⟨2*⌊l/3⌋₊,⌊t⌋₊,⌈r⌉₊,⌊v⌋₊⟩

structure Room (σ : Bool) (l t r v X : ℝ) : Prop where
  pos : 0<X
  front : 12≤l
  back : 1≤r
  large : σ=true → 3≤r
  left : l≤t
  right : r≤v
  low : 4*X≤l*r
  high : t*v≤160*X

variable {m n : ℕ} {l t r v Y : ℝ}
theorem port_lower (hl : 12≤l) (hm : l≤(m:ℕ)) : (port l t r v).H< m := by
  have hf := Nat.floor_le (by linarith : 0≤l/3)
  unfold port
  simp only
  exact_mod_cast (show (2:ℝ)*⌊l/3⌋₊< m by linarith)

theorem port_left (hl : 12≤l) (hm : l≤(m:ℕ)) (ht : (m:ℝ)≤t) :
    m∈(port l t r v).rows :=
  mem_Ioc.mpr ⟨port_lower hl hm,Nat.le_floor ht⟩

theorem port_right (hn : r≤(n:ℕ)) (hv : (n:ℝ)≤v) :
    n∈(port l t r v).cols :=
  mem_Icc.mpr ⟨Nat.ceil_le.mpr hn,Nat.le_floor hv⟩

theorem Room.fit (h : Room (σ:=σ) l t r v Y) :
    Rect.Fit (port l t r v) σ Y := by
  have hf := h.front
  have hr := h.back
  have ht := h.left
  have hv := h.right
  have hu : l/4≤(⌊l/3⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (l/3)]
  have hx : 2*⌊l/3⌋₊≤⌊t⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (by linarith : 0≤l/3)]
  have hi : 0<⌈r⌉₊ := Nat.ceil_pos.mpr (by linarith)
  refine ⟨h.pos,hi,?_,?_,?_,hx⟩
  · intro he
    show 2<⌈r⌉₊
    exact_mod_cast (show (2:ℝ)<⌈r⌉₊ by linarith [Nat.le_ceil r,h.large he])
  · simp only [port,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.cast_mul]
    exact (show Y≤l/4*r by linarith [h.low]).trans (mul_le_mul hu (Nat.le_ceil _) (by linarith)
      (by positivity))
  · have h₀ : 0<⌊t⌋₊ := Nat.floor_pos.mpr (by linarith)
    have h₁ : 0<⌊v⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hp := h.pos
    simp only [port]
    apply (log_lt_iff_lt_exp (by positivity)).mpr
    apply lt_of_le_of_lt _ (exp_lt_exp.mpr (show (6:ℝ)<2*π by linarith [pi_gt_three]))
    have he : (320:ℝ)≤exp 6 := by
      rw [show (6:ℝ)=↑(6:ℕ)*1 by norm_num,exp_nat_mul]
      exact le_trans (by norm_num : (320:ℝ)≤(27/10:ℝ)^6)
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
    apply le_trans _ he
    rw [div_le_iff₀ hp]
    push_cast
    have hh := mul_le_mul (Nat.floor_le (by linarith : 0≤t)) (Nat.floor_le (by linarith : 0≤v))
      (Nat.cast_nonneg _) (by linarith)
    linarith [h.high]
end Chart
end Local
end ChenMoving.Tw
end
end
