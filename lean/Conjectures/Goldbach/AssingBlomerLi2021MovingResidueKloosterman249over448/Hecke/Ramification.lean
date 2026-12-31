import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Hecke.Dilation
-- SPDX-License-Identifier: Apache-2.0

/-! ### FiniteLift -/

/-! A unique lift at a prime dividing the progression modulus. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {p w k v : ℕ}

lemma offset_exists (hp : 0 < p) (h : p.Coprime v) (z : ℤ) :
    ∃ u : ℤ, (p:ℤ) ∣ z + v*u := by
  have : NeZero p := ⟨hp.ne'⟩
  let x := -(v:ZMod p)⁻¹ * z
  refine ⟨(x.val:ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold x
  rw [←mul_assoc,mul_neg,ZMod.coe_mul_inv_eq_one _ h.symm,
    neg_mul,one_mul,add_neg_cancel]

lemma combine_crt (hp : 0 < p) (h : p.Coprime v) {m : ℤ}
    (hm : (m:ZMod k)=1) :
    ∃ z : ℤ, (z:ZMod (p*k))=1 ∧ (z:ZMod (k*v))=m := by
  have ht : (k:ℤ) ∣ m-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    (by rw [Int.cast_sub,hm,Int.cast_one,sub_self])
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,c,hb⟩ := offset_exists hp h a
  refine ⟨m+(↑(k*v):ℤ)*b,?_,by rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_self,zero_mul,add_zero]⟩
  rw [←Int.cast_one (R:=ZMod (p*k)),ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨-c,?_⟩
  push_cast
  linear_combination -ha-(k:ℤ)*hb

lemma combine_unique (h : p.Coprime v) (x y : ℤ)
    (hx : (x:ZMod (p*k))=1) (hy : (y:ZMod (p*k))=1)
    (he : (x:ZMod (k*v))=y) : (x:ZMod (p*(k*v)))=y := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (hx.trans hy.symm)
  by_cases hk : k = 0
  · have he0 : y-x=0 := by simpa [hk] using hu
    rw [sub_eq_zero.mp he0]
  rw [hu,Nat.cast_mul,Nat.cast_mul,mul_comm (p:ℤ),mul_assoc,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hk)] at hd
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
  obtain ⟨l,hl⟩ := Int.natCast_dvd.mpr (h.dvd_of_dvd_mul_left hd)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,hu,hl,Nat.cast_mul,mul_left_comm,←mul_assoc]
  exact dvd_mul_right ..

end MovingPlane.Hecke
end

/-! ### FiniteMap -/

/-! Bijection between the two sets of restricted units. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {p w k v : ℕ}

lemma reduce_nat {m n : ℕ} [NeZero n] (hd : m ∣ n) (x : (ZMod n)ˣ) :
    (↑((x:ZMod n).val:ℤ):ZMod m) = ZMod.castHom hd (ZMod m) x := by
  rw [Int.cast_natCast,←map_natCast (ZMod.castHom hd (ZMod m)) (x:ZMod n).val,
    ZMod.natCast_zmod_val]

lemma lift_coprime (z : ℤ) {y : (ZMod w)ˣ} [NeZero (p*w)] 
    (hz : (z:ZMod (p*k))=1) (he : (z:ZMod w)=y) :
    (z:ZMod (p*w)).val.Coprime (p*w) := by
  rw [Nat.coprime_mul_iff_right,←ZMod.isUnit_iff_coprime,←ZMod.isUnit_iff_coprime]
  have h₁ : (z:ZMod p)=1 := by
    simpa using congrArg (ZMod.castHom (dvd_mul_right p k) (ZMod p)) hz
  have h₂ {n : ℕ} (hd : n ∣ p*w) :
      ((z:ZMod (p*w)).val:ZMod n) = z := by
    rw [←map_natCast (ZMod.castHom hd (ZMod n)) (z:ZMod (p*w)).val,
      ZMod.natCast_zmod_val,map_intCast]
  rw [h₂ (dvd_mul_right ..),h₂ (dvd_mul_left ..),h₁,he]
  exact ⟨isUnit_one,y.isUnit⟩

lemma up_proj [NeZero (p*(k*v))] (hp : 0 < p) (h : p.Coprime v)
    [NeZero (k*v)] {y : (ZMod (k*v))ˣ}
    (hy : ZMod.castHom (dvd_mul_right k v) (ZMod k) y=1) :
    ∃ x : (ZMod (p*(k*v)))ˣ,
      ZMod.castHom (mul_dvd_mul (dvd_refl p) (dvd_mul_right k v)) (ZMod (p*k)) x=1 ∧
      ZMod.unitsMap (dvd_mul_left (k*v) p) x=y := by
  obtain ⟨z,hz,he⟩ := combine_crt hp h ((reduce_nat _ y).trans hy)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at he
  let x := ZMod.unitOfCoprime _ (lift_coprime z hz he)
  have hx : (x:ZMod (p*(k*v))) = z :=
    (ZMod.coe_unitOfCoprime ..).trans (ZMod.natCast_zmod_val _)
  refine ⟨x,?_,?_⟩
  · rw [hx,map_intCast,hz]
  apply Units.ext
  change ZMod.castHom (dvd_mul_left (k*v) p) (ZMod (k*v)) x=y
  rw [hx,map_intCast,he]

lemma inj_proj [NeZero (p*(k*v))] (h : p.Coprime v)
    {x y : (ZMod (p*(k*v)))ˣ}
    (hx : ZMod.castHom (mul_dvd_mul (dvd_refl p) (dvd_mul_right k v)) (ZMod (p*k)) x=1)
    (hy : ZMod.castHom (mul_dvd_mul (dvd_refl p) (dvd_mul_right k v)) (ZMod (p*k)) y=1)
    (he : ZMod.unitsMap (dvd_mul_left (k*v) p) x = ZMod.unitsMap (dvd_mul_left (k*v) p) y) :
    x = y := by
  have hh := congrArg Units.val he
  have hv := combine_unique h _ _ ((reduce_nat _ x).trans hx) ((reduce_nat _ y).trans hy)
    ((reduce_nat (dvd_mul_left ..) x).trans (hh.trans (reduce_nat (dvd_mul_left (k*v) p) y).symm))
  rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hv
  exact Units.ext hv

end MovingPlane.Hecke
end

/-! ### FiniteProject -/

/-! Removing one progression factor from both the modulus and the multiplier. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {p w k v : ℕ}

lemma project_low [NeZero (p*(k*v))] {x : (ZMod (p*(k*v)))ˣ}
    (hx : ZMod.castHom (mul_dvd_mul (dvd_refl p) (dvd_mul_right k v)) (ZMod (p*k)) x=1) :
    ZMod.castHom ((dvd_mul_right k v).trans (dvd_mul_left (k*v) p)) (ZMod k) x=1 := by
  have he := congrArg (ZMod.castHom (dvd_mul_left k p) (ZMod k)) hx
  rwa [←RingHom.comp_apply,ZMod.castHom_comp,map_one] at he

lemma project_sum (A : ℕ+) (hk : 0 < k) (hv : 0 < v) (h : A.val.Coprime v) (m n : ℤ) :
    (col (A.val*k) (A.val*(k*v))).kloosterman (A.val*m) (A.val*n) =
      (col k (k*v)).kloosterman m n := by
  have : NeZero (k*v) := ⟨(Nat.mul_pos hk hv).ne'⟩
  have : NeZero (A.val*(k*v)) := ⟨(Nat.mul_pos A.pos (Nat.mul_pos hk hv)).ne'⟩
  have hh := mul_dvd_mul (dvd_refl A.val) (dvd_mul_right k v)
  have hl := dvd_mul_right k v
  rw [col_sum hh,col_sum hl]
  let π := ZMod.unitsMap (dvd_mul_left (k*v) A.val)
  refine sum_bij_ne_zero (fun x _ _ => π x) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro x hx h₁ y hy h₂ he
    exact inj_proj h (by_contra (fun hz => h₁ (ite_eq_right hz)))
      (by_contra (fun hz => h₂ (ite_eq_right hz))) he
  · intro y hy h₁
    obtain ⟨x,hx,he⟩ := up_proj A.pos h (y:=y) (by_contra (fun hz => h₁ (ite_eq_right hz)))
    refine ⟨x,mem_univ _,?_,he⟩
    rw [summand,ite_eq_left hx]
    have hh' := lift_summand A hl m n x
    rw [he,summand,ite_eq_left (project_low hx)] at hh'
    exact hh'.symm ▸ h₁
  intro x hx he
  have hx' : ZMod.castHom hh (ZMod (A.val*k)) x=1 :=
    by_contra fun hz => he (ite_eq_right hz)
  unfold π
  rw [←lift_summand A hl m n x,summand,summand,ite_eq_left hx',
    ite_eq_left (project_low hx')]

lemma norm_project (A : ℕ+) (hk : 0 < k) (hv : 0 < v) (h : A.val.Coprime v) (m n : ℤ) :
    normK (A.val*k) (A.val*(k*v)) 1 (A.val*m) (A.val*n) =
      (A.val:ℂ)⁻¹*normK k (k*v) 1 m n := by
  rw [normK,normK,tag_one,tag_one,project_sum A hk hv h,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end MovingPlane.Hecke
end

/-! ### FiniteRamified -/

/-! The two kinds of reduction at a prime dividing the level. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {w k v : ℕ} (A D : ℕ+) {U : Strip} (a : Batch U i)

lemma fixed_prime (hp : Nat.Prime A.val) (hw : 0 < w) :
    allowance A w = (if A.val ∣ w then (A.val:ℝ)⁻¹ else 0)+(1-(A.val:ℝ)⁻¹) := by
  rw [allowance_prod A hw,hp.primeFactors,prod_singleton]

lemma modulus_down (hw : 0 < w) (h : k ∣ w) (m n : ℤ) :
    normK k (A.val*w) 1 ((A*D).val*m) ((A*D).val*n) =
      (allowance A w:ℂ)*normK k w 1 (D.val*m) (D.val*n) := by
  rw [normK,normK,tag_one,tag_one,PNat.mul_coe,Nat.cast_mul,mul_assoc,mul_assoc,
    lift_kl A hw h,Nat.cast_mul]
  have ha : (A.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  have hw' : (w:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  field_simp

theorem down_slice (hw : 0 < w) (hk : k ∣ w) :
    slice (grow (A*D) a) (grow (A*D) a) k (A.val*w) 1 =
    A.val * ((allowance A w:ℂ) * slice (grow D a) (grow D a) k w 1) := by
  simp only [slice,grow,mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [item,item,modulus_down A D hw hk,arch_down A D hw hk]
  ring

lemma project_item (hk : 0 < k) (hv : 0 < v) (h : A.val.Coprime v)
    (m n : ℤ) (F H : Amplitude) :
    item (A.val*k) (A.val*(k*v)) 1 i i ((A*D).val*m) ((A*D).val*n)
      (lengthen (A*D) F) (lengthen (A*D) H) =
      item k (k*v) 1 i i (D.val*m) (D.val*n) (lengthen D F) (lengthen D H) := by
  rw [item,item,PNat.mul_coe,Nat.cast_mul,mul_assoc,mul_assoc,norm_project A hk hv h,
    arch_reduce A (Nat.mul_pos hk hv) (mul_dvd_mul (dvd_refl A.val) (dvd_mul_right k v))
      (dvd_mul_right ..),reduce_lengthen,reduce_lengthen]
  have ha : (A.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  field_simp

lemma project_slice (hk : 0 < k) (hv : 0 < v) (h : A.val.Coprime v) :
    slice (grow (A*D) a) (grow (A*D) a) (A.val*k) (A.val*(k*v)) 1 =
    slice (grow D a) (grow D a) k (k*v) 1 := by
  simp only [slice,grow]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ =>
    project_item A D hk hv h _ _ _ _

end MovingPlane.Hecke
end

/-! ### FiniteBalance -/

/-! A nonnegative norm comparable to the Gram norm with exact linear reduction rules. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index Filter
variable {i : Bool} {U : Strip} (a : Batch U i) (A D K V : ℕ+) {w v k : ℕ}

def station (K V : ℕ+) : Level := ⟨K,K,V,K.pos,K.pos,V.pos,dvd_refl _⟩

def bill (a : Batch U i) (L : Level) :=
  gram a L U.cover - (zero a L U.cover).re + 2*reserve a

def score (a : Batch U i) (K V D : ℕ+) :=
  bill (grow D a) (station K V) / D.val

def column (a : Batch U i) (D : ℕ+) (k w : ℕ) :=
  2*(slice (grow D a) (grow D a) k w 1).re / D.val

def rows (a : Batch U i) (K V D : ℕ+) (W : ℝ) :=
  ∑ v ∈ block W, column a D K.val (K.val*V.val*v)

lemma bill_eq (L : Level) :
    ∀ᶠ W in atTop, pair a a L 1 1 W + 2*reserve a = bill a L := by
  have hu : ((1:ℕ):ZMod L.k)*(1:ℕ)=1 := by simp
  filter_upwards [eventually_ge_atTop (2*U.cover^2)] with W hw
  have hh := decompose_pair hu a a le_rfl le_rfl hw
  have hr : (room L 1 1 hu U.cover).active false true = (flat L U.cover).active i i := by
    ext x
    rw [Room.mem_active,Room.mem_active]
    change (x ∈ channel L 1 ∧ _) ↔ _
    rw [channel_one]
    rfl
  have hc : (room L 1 1 hu U.cover).corr false true a.signal a.signal =
      (flat L U.cover).corr i i a.signal a.signal := by simp only [Room.corr,Room.orbit,hr]
  have hz : (room L 1 1 hu U.cover).slice false true 0 a.signal a.signal = zero a L U.cover := by
    simp only [Room.slice,Room.fibre,hr,zero]
  rw [hc,hz,corr_norm a L le_rfl] at hh
  have hh' := congrArg Complex.re hh
  simp only [Complex.ofReal_re,Complex.add_re,Complex.conj_re] at hh'
  unfold bill gram pair
  linarith only [hh']

lemma bounds_bill (L : Level) :
    total a L ≤ bill a L ∧ bill a L ≤ 3*total a L := by
  have hb := abs_le.mp ((Complex.abs_re_le_norm _).trans (zero_le a L U.cover))
  have hn := gram_nn a L U.cover
  unfold total bill reserve
  constructor <;> linarith only [hb.1,hb.2,hn]

lemma score_value :
    ∀ᶠ W in atTop, rows a K V D W + 2*reserve a = score a K V D := by
  filter_upwards [bill_eq (grow D a) (station K V)] with W hw
  rw [score,←hw,grow_reserve,add_div,mul_left_comm 2 (D.val:ℝ),mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr D.pos.ne'),pair,←two_mul,pieces,Complex.re_sum,
    mul_sum,sum_div]
  rfl

lemma score_bounds :
    gain a (station K V) D ≤ score a K V D ∧
      score a K V D ≤ 3*gain a (station K V) D := by
  rw [score,gain,←mul_div_assoc]
  have h := bounds_bill (grow D a) (station K V)
  exact ⟨div_le_div_of_nonneg_right h.1 (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)⟩

lemma score_nn : 0 ≤ score a K V D := (gain_nn ..).trans (score_bounds a D K V).1

end MovingPlane.Hecke
end

/-! ### FiniteColumn -/

/-! Exact reduction when the prime already divides the smaller level. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index Filter
variable {i : Bool} {U : Strip} (a : Batch U i) (A D K V : ℕ+) {w v k : ℕ}

lemma column_down (hw : 0 < w) (hk : k ∣ w) :
    column a (A*D) k (A.val*w) =
      allowance A w * column a D k w := by
  rw [column,column,down_slice A D a hw hk,←Complex.ofReal_natCast,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,PNat.mul_coe,Nat.cast_mul]
  have ha := (Nat.cast_pos.mpr A.pos : (0:ℝ) < A.val)
  have hd := (Nat.cast_pos.mpr D.pos : (0:ℝ) < D.val)
  field_simp

lemma column_project (hk : 0 < k) (hv : 0 < v) (h : A.val.Coprime v) :
    column a (A*D) (A.val*k) (A.val*(k*v)) =
      (A.val:ℝ)⁻¹ * column a D k (k*v) := by
  rw [column,column,project_slice A D a hk hv h,PNat.mul_coe,Nat.cast_mul]
  have ha := (Nat.cast_pos.mpr A.pos : (0:ℝ) < A.val)
  have hd := (Nat.cast_pos.mpr D.pos : (0:ℝ) < D.val)
  field_simp

lemma column_full (hp : Nat.Prime A.val) (hw : 0 < w) (hk : k ∣ w) (h : A.val ∣ w) :
    column a (A*D) k (A.val*w) = column a D k w := by
  rw [column_down a A D hw hk,fixed_prime A hp hw,ite_eq_left h]
  ring

lemma row_full (hp : Nat.Prime A.val) (h : A.val ∣ K.val*V.val) (W : ℝ) :
    rows a K (A*V) (A*D) W = rows a K V D W := by
  refine sum_congr rfl fun x hx => ?_
  rw [PNat.mul_coe,mul_left_comm K.val A.val, mul_assoc A.val]
  exact column_full a A D hp (Nat.mul_pos (Nat.mul_pos K.pos V.pos) (mem_block.mp hx).1)
    ((dvd_mul_right ..).trans (dvd_mul_right ..)) (dvd_mul_of_dvd_left h _)

theorem ramified_full (hp : Nat.Prime A.val) (h : A.val ∣ K.val*V.val) :
    score a K (A*V) (A*D) = score a K V D := by
  obtain ⟨W,h₁,h₂⟩ := ((score_value a (A*D) K (A*V)).and (score_value a D K V)).exists
  rw [←h₁,←h₂,row_full a A D K V hp h]

lemma select_rows (W : ℝ) :
    ∑ x ∈ block W with A.val ∣ x, column a D K.val (K.val*V.val*x) =
      rows a K (A*V) D (W/A.val) := by
  have ha : (0:ℝ) < A.val := Nat.cast_pos.mpr A.pos
  have he (x : ℕ) : x ∈ block (W/A.val) ↔ A.val*x ∈ block W := by
    rw [mem_block,mem_block,le_div_iff₀ ha,Nat.cast_mul,mul_comm (A.val:ℝ)]
    exact and_congr (Nat.mul_pos_iff_of_pos_left A.pos).symm Iff.rfl
  symm
  refine sum_bij (fun x _ => A.val*x) (fun x hx =>
    mem_filter.mpr ⟨(he x).mp hx,dvd_mul_right ..⟩)
    (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left A.pos) ?_ ?_
  · intro v hv
    obtain ⟨hv,⟨t,rfl⟩⟩ := mem_filter.mp hv
    exact ⟨t,(he t).mpr hv,rfl⟩
  intro x _
  rw [PNat.mul_coe]
  congr 1
  ring

end MovingPlane.Hecke
end

/-! ### FiniteLevelDown -/

/-! When the level contains the prime just once the reduced norms enter as a convex combination. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index Filter
variable {i : Bool} {U : Strip} (a : Batch U i) (A D K V : ℕ+) {w v k : ℕ}

lemma row_first (hp : Nat.Prime A.val) (h : ¬ A.val ∣ K.val*V.val) (W : ℝ) :
    rows a K (A*V) (A*D) W = (1-(A.val:ℝ)⁻¹)*rows a K V D W +
      (A.val:ℝ)⁻¹*rows a K (A*V) D (W/A.val) := by
  rw [←select_rows]
  simp only [rows,sum_filter,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hw := Nat.mul_pos (Nat.mul_pos K.pos V.pos) (mem_block.mp hx).1
  rw [PNat.mul_coe,mul_left_comm K.val A.val,mul_assoc A.val,column_down a A D hw
    ((dvd_mul_right ..).trans (dvd_mul_right ..)),fixed_prime A hp hw]
  have he : A.val ∣ K.val*V.val*x ↔ A.val ∣ x := hp.dvd_mul.trans (or_iff_right h)
  by_cases hh : A.val ∣ x <;> simp [he,hh]; ring

theorem ramified_first (hp : Nat.Prime A.val) (h : ¬ A.val ∣ K.val*V.val) :
    score a K (A*V) (A*D) = (1-(A.val:ℝ)⁻¹)*score a K V D +
      (A.val:ℝ)⁻¹*score a K (A*V) D := by
  obtain ⟨W,h₁,h₂,h₃⟩ := ((score_value a (A*D) K (A*V)).and
    ((score_value a D K V).and (large_div A (score_value a D K (A*V))))).exists
  rw [←h₁,←h₂,←h₃,row_first a A D K V hp h]
  ring

theorem ramified_max (hp : Nat.Prime A.val) :
    score a K (A*V) (A*D) ≤ max (score a K V D) (score a K (A*V) D) := by
  by_cases h : A.val ∣ K.val*V.val
  · rw [ramified_full a A D K V hp h]
    exact le_max_left ..
  rw [ramified_first a A D K V hp h]
  let z := max (score a K V D) (score a K (A*V) D)
  have h₀ : 0 ≤ 1-(A.val:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast A.pos))
  refine (add_le_add (mul_le_mul_of_nonneg_left (show score a K V D ≤ z from le_max_left ..) h₀)
    (mul_le_mul_of_nonneg_left (show score a K (A*V) D ≤ z from le_max_right ..)
      (by positivity))).trans_eq ?_
  change _ = z
  ring

end MovingPlane.Hecke
end

/-! ### FiniteFactorDown -/

/-! A difference of two adjacent levels when the multiplier shares a prime with the progression. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index Filter
variable {i : Bool} {U : Strip} (a : Batch U i) (A D K V : ℕ+) {w v k : ℕ}

lemma multiple_rows (hp : Nat.Prime A.val) (W : ℝ) :
    ∑ x ∈ block W with A.val ∣ x,
      column a (A*D) (A*K).val ((A*K).val*V.val*x) = rows a (A*K) V D (W/A.val) := by
  rw [select_rows]
  refine sum_congr rfl fun x hx => ?_
  rw [PNat.mul_coe A V]
  rw [mul_left_comm (A*K).val A.val,mul_assoc A.val]
  exact column_full a A D hp (Nat.mul_pos (Nat.mul_pos (A*K).pos V.pos) (mem_block.mp hx).1)
    ((dvd_mul_right ..).trans (dvd_mul_right ..))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)

lemma rest_rows (hp : Nat.Prime A.val) (h : ¬ A.val ∣ V.val) (W : ℝ) :
    ∑ x ∈ block W with ¬ A.val ∣ x,
      column a (A*D) (A*K).val ((A*K).val*V.val*x) =
      (A.val:ℝ)⁻¹*(rows a K V D W-rows a K (A*V) D (W/A.val)) := by
  rw [←select_rows]
  have hh := sum_filter_add_sum_filter_not (block W) (fun x => A.val ∣ x)
    (fun x => column a D K.val (K.val*V.val*x))
  unfold rows
  rw [←hh,add_sub_cancel_left,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  have hv' := (hp.coprime_iff_not_dvd.mpr h).mul_right (hp.coprime_iff_not_dvd.mpr hv)
  simp only [PNat.mul_coe,mul_assoc]
  exact column_project a A D K.pos (Nat.mul_pos V.pos (mem_block.mp hx).1) hv'

lemma row_progression (hp : Nat.Prime A.val) (h : ¬ A.val ∣ V.val) (W : ℝ) :
    rows a (A*K) V (A*D) W = rows a (A*K) V D (W/A.val) +
      (A.val:ℝ)⁻¹*(rows a K V D W-rows a K (A*V) D (W/A.val)) := by
  rw [←multiple_rows a A D K V hp,←rest_rows a A D K V hp h,sum_filter_add_sum_filter_not]
  rfl

theorem ramified_progression (hp : Nat.Prime A.val) (h : ¬ A.val ∣ V.val) :
    score a (A*K) V (A*D) = score a (A*K) V D +
      (A.val:ℝ)⁻¹*(score a K V D-score a K (A*V) D) := by
  obtain ⟨W,h₁,h₂,h₃,h₄⟩ := ((score_value a (A*D) (A*K) V).and
    ((large_div A (score_value a D (A*K) V)).and
      ((score_value a D K V).and (large_div A (score_value a D K (A*V)))))).exists
  rw [←h₁,←h₂,←h₃,←h₄,row_progression a A D K V hp h]
  ring

end MovingPlane.Hecke
end

/-! ### FiniteTelescope -/

/-! Removing high powers at a prime of the progression by telescoping. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index Filter
variable {i : Bool} {U : Strip} (a : Batch U i) (A D K V : ℕ+) {w v k : ℕ}

lemma telescope (hp : Nat.Prime A.val) (h : ¬ A.val ∣ V.val) (hk : A.val ∣ K.val) (j : ℕ) :
    score a (A*K) V (A^(j+1)) + (A.val:ℝ)⁻¹*score a K (A*V) 1 =
    score a (A*K) V 1 + (A.val:ℝ)⁻¹*score a K V (A^j) := by
  induction j with
  | zero =>
    rw [pow_one,pow_zero]
    have hh := ramified_progression a A 1 K V hp h
    rw [mul_one] at hh
    linarith only [hh]
  | succ j ih =>
    have hh := ramified_progression a A (A^(j+1)) K V hp h
    have h₃ := ramified_full a A (A^j) K V hp (dvd_mul_of_dvd_left hk V.val)
    rw [←pow_succ'] at hh h₃
    rw [hh,h₃]
    linarith only [ih]

lemma descent (hp : Nat.Prime A.val) (h : ¬ A.val ∣ V.val) (hk : A.val ∣ K.val) (j : ℕ) :
    score a (A*K) V (A^(j+1)) ≤ score a (A*K) V 1 + (A.val:ℝ)⁻¹*score a K V (A^j) := by
  rw [←telescope a A K V hp h hk]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (score_nn ..))

lemma descent_all (hp : Nat.Prime A.val) (h : ¬ A.val ∣ V.val) (j : ℕ) :
    score a (A*K) V (A^j) ≤ score a (A*K) V 1 +
      (A.val:ℝ)⁻¹ * ∑ u ∈ range j, score a K V (A^u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := ramified_progression a A (A^j) K V hp h
    rw [←pow_succ'] at hh
    rw [hh,sum_range_succ]
    have he := mul_nonneg (show 0 ≤ (A.val:ℝ)⁻¹ by positivity) (score_nn a (A^j) K (A*V))
    linarith only [ih,he]

lemma score_one :
    score a K V 1 ≤ 3*total a (station K V) := by
  simpa only [gain_one] using (score_bounds a 1 K V).2

end MovingPlane.Hecke
end

/-! ### FiniteTraceIndex -/

/-! Relative cosets of an additional congruence condition on the lower right entry. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index Filter
variable {i : Bool} {U : Strip} (a : Batch U i) (A D K V : ℕ+) {w v k : ℕ}

open Motion

lemma same_q :
    (raise (station K V) D).q = (station (D*K) V).q := by
  rw [raise_q]
  simp only [Level.q,station,PNat.mul_coe]
  ring

lemma narrow_sub : (station (D*K) V).straight ⊆ (raise (station K V) D).straight := by
  rintro x ⟨b,c,d,e,h,hd,hb,he⟩
  rw [←same_q D K V] at hd
  have ht (z : ℤ) (hz : (z:ZMod (D*K).val)=1) : (z:ZMod K)=1 := by
    have hh : K.val ∣ (D*K).val := dvd_mul_left ..
    have hg := congrArg (ZMod.castHom hh (ZMod K.val)) hz
    rwa [map_intCast,map_one] at hg
  exact ⟨b,c,d,e,h,hd,ht b hb,ht e he⟩

def depth (K D : ℕ+) (x : Motion) := (↑((last x-1)/(K.val:ℤ)):ZMod D.val)

variable {x y : Motion}

lemma depth_eq (hx : x ∈ (raise (station K V) D).straight) :
    (K.val:ℤ)*((last x-1)/(K.val:ℤ)) = last x-1 := by
  obtain ⟨a,b,c,d,h,_,_,hd⟩ := hx
  change (d:ZMod K)=1 at hd
  rw [last,((Level.straight_coord ..).mp h).2.2.2,Int.floor_intCast]
  exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    (by rw [Int.cast_sub,hd,Int.cast_one,sub_self]))

lemma last_eq (hx : x ∈ (raise (station K V) D).straight)
    (hy : y ∈ (raise (station K V) D).straight) (he : depth K D x = depth K D y) :
    (last x:ZMod (D*K).val) = last y := by
  unfold depth at he
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,PNat.mul_coe,Nat.cast_mul]
  refine ⟨z,?_⟩
  linear_combination (K.val:ℤ)*hz + depth_eq D K V hx - depth_eq D K V hy

lemma bottom_det {L : Level} {a b c d : ℤ}
    (hx : Level.coord 1 x a b c d) (hd : (L.q:ℤ) ∣ c) : (a:ZMod L.k)*d = 1 := by
  have h := congrArg (fun z : ℤ => (z:ZMod L.k)) (Level.straight_det hx)
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_one,L.zero_res hd,mul_zero,sub_zero] using h

lemma depth_coset (hx : x ∈ (raise (station K V) D).straight)
    (hy : y ∈ (raise (station K V) D).straight) (he : depth K D x = depth K D y) :
    coset (station (D*K) V) x = coset (station (D*K) V) y := by
  have hd := last_eq D K V hx hy he
  obtain ⟨a,b,c,d,h,hc,_⟩ := hx
  obtain ⟨e,f,g,l,h',hg,_⟩ := hy
  rw [last,last,((Level.straight_coord ..).mp h).2.2.2,
    ((Level.straight_coord ..).mp h').2.2.2,Int.floor_intCast,Int.floor_intCast] at hd
  rw [same_q D K V] at hc hg
  have h₁ := bottom_det h hc
  have h₂ := bottom_det h' hg
  let L := station (D*K) V
  have h₃ : (d:ZMod L.k)=l := hd
  rw [coset_eq]
  obtain ⟨ha,hb,hc',hd'⟩ := h
  obtain ⟨he,hf,hg',hl⟩ := h'
  refine ⟨a*l+b*(-g),a*(-f)+b*e,c*l+d*(-g),c*(-f)+d*e,
    by simp [Level.coord,mul_a,mul_b,mul_c,mul_d,inv_a,inv_b,inv_c,inv_d,ha,hb,hc',hd',he,hf,hg',hl],
    dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_right (dvd_neg.mpr hg) _),?_,?_⟩
  · simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,L.zero_res hg,neg_zero,mul_zero,add_zero]
    rwa [←h₃]
  simp only [Int.cast_add,Int.cast_mul,L.zero_res hc,zero_mul,zero_add,h₃]
  exact (mul_comm _ _).trans h₂

end MovingPlane.Hecke
end

/-! ### FiniteRaise -/

/-! Cost of lifting a reduced norm to the original progression and level. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index Filter
variable {i : Bool} {U : Strip} (a : Batch U i) (A D K V : ℕ+) {w v k : ℕ}

open WattEnergy

lemma narrow_rank : IndexBound (raise (station K V) D) (station (D*K) V) D.val := by
  refine ⟨narrow_sub D K V,fun s hs => ?_⟩
  let R := s.image (coset (station (D*K) V))
  have hr (w : R) : ∃ x ∈ s, coset (station (D*K) V) x = w.val := mem_image.mp w.property
  choose x hx he using hr
  let f := fun w : R => depth K D (x w)
  have hin : Function.Injective f := by
    intro w z h
    exact Subtype.ext ((he w).symm.trans
      ((depth_coset D K V (hs _ (hx w)) (hs _ (hx z)) h).trans (he z)))
  have : NeZero D.val := ⟨D.pos.ne'⟩
  have h := Fintype.card_le_of_injective f hin
  rw [ZMod.card,Fintype.card_coe] at h
  exact Nat.cast_le.mpr h

lemma tau_one (D : ℕ+) : 1 ≤ tau D.val := by
  have h : D.val.divisors.Nonempty := ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,D.pos.ne'⟩⟩
  exact_mod_cast (card_pos.mpr h)

def indexCost (D : ℕ+) := (D.val:ℝ)^2 * tau D.val

lemma index_one (D : ℕ+) : 1 ≤ indexCost D :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast D.pos)) (tau_one D)

theorem total_raise : total a (station K V) ≤ indexCost D * total a (station (D*K) V) := by
  have hh := raise_corr (packet (station K V) a le_rfl) i D
  have ht := comparison (narrow_rank D K V) (packet (raise (station K V) D) a le_rfl) i
  have hp : 0 ≤ (D.val:ℝ) * tau D.val :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (tau_one _))
  rw [total,total,mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left (reserve_nn _) (index_one D))
  refine (hh.trans (mul_le_mul_of_nonneg_left ht hp)).trans_eq ?_
  rw [indexCost,gram]
  ring

def basisCost (a : Batch U i) (A K V : ℕ+) :=
  total a (station K V) + tax a (station K V) A

lemma basis_nn : 0 ≤ basisCost a A K V := add_nonneg (total_nn ..) (tax_nn ..)

theorem basis_raise : basisCost a A K V ≤ indexCost D * basisCost a A (D*K) V := by
  rw [basisCost,basisCost,mul_add,tax,tax,mul_left_comm (indexCost D) (A.val:ℝ)]
  exact add_le_add (total_raise a D K V)
    (mul_le_mul_of_nonneg_left (total_raise (drop A a) D K V) (Nat.cast_nonneg _))

end MovingPlane.Hecke
end

/-! ### FiniteSelectLevel -/

/-! Selecting a reduced level divisor with no accumulation of local comparison constants. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index Filter
variable {i : Bool} {U : Strip} (a : Batch U i) (A D K V : ℕ+) {w v k : ℕ}

def EndPoint (A V : ℕ+) (j : ℕ) := j = 0 ∨ ¬ A.val ∣ V.val

theorem choose_level (hp : Nat.Prime A.val) (j : ℕ) :
    ∃ F W : ℕ+, V=F*W ∧ F ∣ A^j ∧ ∃ l ≤ j, EndPoint A W l ∧
      score a K V (A^j) ≤ score a K W (A^l) := by
  induction j generalizing V with
  | zero => exact ⟨1,V,(one_mul V).symm,one_dvd _,0,le_rfl,Or.inl rfl,le_rfl⟩
  | succ j ih =>
    by_cases hv : A.val ∣ V.val
    swap
    · exact ⟨1,V,(one_mul V).symm,one_dvd _,_,le_rfl,Or.inr hv,le_rfl⟩
    obtain ⟨u,rfl⟩ := PNat.dvd_iff.mpr hv
    have hh := ramified_max a A (A^j) K u hp
    rw [←pow_succ'] at hh
    rcases le_max_iff.mp hh with h|h
    · obtain ⟨F,W,hW,hF,l,hl,he,hs⟩ := ih u
      refine ⟨A*F,W,by rw [hW,mul_assoc],?_,l,hl.trans (Nat.le_succ _),he,h.trans hs⟩
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) hF
    obtain ⟨F,W,hW,hF,l,hl,he,hs⟩ := ih (A*u)
    exact ⟨F,W,hW,hF.trans (pow_dvd_pow _ (Nat.le_succ j)),l,hl.trans (Nat.le_succ _),he,
      h.trans hs⟩

end MovingPlane.Hecke
end

/-! ### FiniteSecure -/

/-! Charging only a divisor common to the initial progression and the removed prime power. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {a : Batch U i} {A D K V : ℕ+} {α Z : ℝ} {j : ℕ}

def Input (a : Batch U i) (A : ℕ+) (α : ℝ) :=
  ∀ L : Level, A.val.Coprime L.q → Growth (trail a L A) ((A.val:ℝ)^α)

def Secured (a : Batch U i) (A K V : ℕ+) (j : ℕ) (Z : ℝ) :=
  ∀ (d k : ℕ+), K=d*k → d ∣ A^j → basisCost a A k V ≤ (d.val:ℝ)*Z

lemma Secured.base (h : Secured a A K V j Z) : basisCost a A K V ≤ Z := by
  simpa using h 1 K (one_mul K).symm (one_dvd _)

lemma Secured.nn (h : Secured a A K V j Z) : 0 ≤ Z :=
  (basis_nn ..).trans h.base

lemma Secured.reduce (h : Secured a A (A*K) V (j+1) Z) :
    Secured a A K V j (A.val*Z) := by
  intro d k he hd
  have hh := h (A*d) k (by rw [he,mul_assoc])
    (by rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) hd)
  rw [PNat.mul_coe,Nat.cast_mul,mul_comm (A.val:ℝ),mul_assoc] at hh
  exact hh

def factor (K A : ℕ+) := (K.val.gcd A.val:ℝ)

lemma factor_one (K A : ℕ+) : 1 ≤ factor K A := by 
  unfold factor
  exact_mod_cast (show 1 ≤ K.val.gcd A.val from Nat.gcd_pos_of_pos_left A.val K.pos)

lemma Secured.level (hp : Nat.Prime A.val) (a : Batch U i) (K V : ℕ+) (j : ℕ) :
    Secured a A K V j (factor K (A^j)*((j:ℝ)+1)*basisCost a A K V) := by
  intro d k he hd
  have ht : WattEnergy.tau d.val ≤ (j:ℝ)+1 := by
    have hh := card_le_card (Nat.divisors_subset_of_dvd (A^j).pos.ne' (PNat.dvd_iff.mp hd))
    rw [PNat.pow_coe,Nat.divisors_prime_pow hp,card_map,card_range] at hh
    exact_mod_cast hh
  have hg : (d.val:ℝ) ≤ factor K (A^j) := Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ K.pos)
    (Nat.dvd_gcd (PNat.dvd_iff.mp (show d ∣ K from ⟨k,he⟩)) (PNat.dvd_iff.mp hd)))
  have hh := basis_raise a A d k V
  rw [←he,indexCost,show (d.val:ℝ)^2*WattEnergy.tau d.val*basisCost a A K V =
    d.val*(d.val*WattEnergy.tau d.val*basisCost a A K V) by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right 
    (mul_le_mul hg ht (zero_le_one.trans (tau_one _)) (zero_le_one.trans (factor_one ..)))
      (basis_nn ..)) (Nat.cast_nonneg _))

end MovingPlane.Hecke
end

/-! ### FinitePrice -/

/-! The exact local dependence on the exponent and the multiplicity of the prime. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {a : Batch U i} {A D K V : ℕ+} {α Z : ℝ} {j : ℕ}

def height (A : ℕ+) (α : ℝ) (j : ℕ) := ((A^j).val:ℝ)^α

lemma height_one (A : ℕ+) (hα : 0 ≤ α) (j : ℕ) : 1 ≤ height A α j :=
  Real.one_le_rpow (by exact_mod_cast (A^j).pos) hα

lemma height_le {l : ℕ} (A : ℕ+) (hα : 0 ≤ α) (hl : l ≤ j) :
    height A α l ≤ height A α j := by
  apply Real.rpow_le_rpow (by positivity) _ hα
  exact Nat.cast_le.mpr (Nat.le_of_dvd (A^j).pos (PNat.dvd_iff.mp (pow_dvd_pow A hl)))

lemma one_price (h : Secured a A K V j Z) :
    score a K V 1 ≤ 3*Z := by
  exact (score_one ..).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (tax_nn ..)).trans h.base) (by norm_num))

lemma free_price (hp : Nat.Prime A.val) (hk : ¬ A.val ∣ K.val)
    (hv : ¬ A.val ∣ V.val) (hα : 0 ≤ α) (hg : Input a A α)
    (hz : basisCost a A K V ≤ Z) {l : ℕ} (hl : l ≤ j) :
    score a K V (A^l) ≤ 192*((j:ℝ)+1)^2*(height A α j * Z) := by
  have hh : A.val.Coprime (station K V).q :=
    (hp.coprime_iff_not_dvd.mpr hk).mul_right (hp.coprime_iff_not_dvd.mpr hv)
  have hm := prime_power a hp hh hα (hg _ hh) l
  have h₁ : 0 ≤ Z := (basis_nn ..).trans hz
  have h₂ : 0 ≤ height A α j := zero_le_one.trans (height_one A hα j)
  refine (score_bounds a (A^l) K V).2.trans ((mul_le_mul_of_nonneg_left hm (by norm_num)).trans ?_)
  rw [show (192:ℝ) = 3*64 by norm_num, mul_assoc 3, mul_assoc 3]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hl) 1) 2) (by norm_num))
      (mul_le_mul (height_le A hα hl) hz (basis_nn ..) h₂)
      (mul_nonneg (zero_le_one.trans (height_one A hα l)) (basis_nn ..)) (by positivity)

lemma from_free (hp : Nat.Prime A.val) (hk : ¬ A.val ∣ K.val)
    (hv : ¬ A.val ∣ V.val) (hα : 0 ≤ α) (hg : Input a A α)
    (hz : Secured a A K V j Z) :
    score a K V (A^j) ≤ 192*((j:ℝ)+1)^3*(height A α j * Z) := by
  refine (free_price hp hk hv hα hg hz.base le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by decide)) (by norm_num))
    (mul_nonneg (zero_le_one.trans (height_one A hα j)) hz.nn)

end MovingPlane.Hecke
end

/-! ### FiniteCombine -/

/-! One prime-power bound for any progression when the variable level is prime to the multiplier. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {a : Batch U i} {A D K V : ℕ+} {α Z : ℝ} {j : ℕ}

lemma jump_price (A : ℕ+) (hα : 0 ≤ α) (hz : 0 ≤ Z) (j : ℕ) :
    3*Z + (A.val:ℝ)⁻¹*(192*((j:ℝ)+1)^3*(height A α j * (A.val*Z))) ≤ 
    192*((↑(j+1:ℕ):ℝ)+1)^3*(height A α (j+1)*Z) := by
  have ha : (0:ℝ) < A.val := Nat.cast_pos.mpr A.pos
  rw [show (A.val:ℝ)⁻¹*(192*((j:ℝ)+1)^3*(height A α j * (A.val*Z))) =
      192*((j:ℝ)+1)^3*(height A α j * Z) by field_simp,
    Nat.cast_succ]
  have h₁ := mul_le_mul_of_nonneg_right (height_le A hα (Nat.le_succ j)) hz
  have h₂ := le_mul_of_one_le_left hz (height_one A hα (j+1))
  have h₃ : 0 ≤ height A α (j+1)*Z := hz.trans h₂
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans ?_
  have h₄ : 1+((j:ℝ)+1)^3 ≤ ((j:ℝ)+1+1)^3 := by
    nlinarith [show 0 ≤ (j:ℝ) by positivity]
  linarith only [mul_le_mul_of_nonneg_right h₄ h₃,h₂,hz]

lemma one_layer (hp : Nat.Prime A.val) (hk : ¬ A.val ∣ K.val)
    (hv : ¬ A.val ∣ V.val) (hα : 0 ≤ α) (hg : Input a A α)
    (hz : Secured a A (A*K) V (j+1) Z) :
    score a (A*K) V (A^(j+1)) ≤
      192*((↑(j+1:ℕ):ℝ)+1)^3*(height A α (j+1)*Z) := by
  refine (descent_all a A K V hp hv (j+1)).trans (le_trans ?_ (jump_price A hα hz.nn j))
  refine add_le_add (one_price hz) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum (s:=range (j+1)) (fun i hi =>
    free_price hp hk hv hα hg hz.reduce.base (show i ≤ j from Nat.le_of_lt_succ
      (mem_range.mp hi)))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
  ring

theorem progression_price (hp : Nat.Prime A.val) (hv : ¬ A.val ∣ V.val)
    (hα : 0 ≤ α) (hg : Input a A α) (hz : Secured a A K V j Z) :
    score a K V (A^j) ≤ 192*((j:ℝ)+1)^3*(height A α j*Z) := by
  induction j generalizing K Z with
  | zero =>
    simp only [height,pow_zero,PNat.one_coe,Nat.cast_one,Real.one_rpow,Nat.cast_zero,
      zero_add,one_pow,one_mul,mul_one]
    linarith only [one_price hz,hz.nn]
  | succ j ih =>
    by_cases hk : A.val ∣ K.val
    swap
    · exact from_free hp hk hv hα hg hz
    obtain ⟨k,rfl⟩ := PNat.dvd_iff.mpr hk
    by_cases hh : A.val ∣ k.val
    · refine (descent a A k V hp hv hh j).trans (le_trans ?_ (jump_price A hα hz.nn j))
      exact add_le_add (one_price hz)
        (mul_le_mul_of_nonneg_left (ih hz.reduce) (by positivity))
    exact one_layer hp hh hv hα hg hz

end MovingPlane.Hecke
end

/-! ### FiniteLocalPrice -/

/-! A pointwise estimate valid for every level and every prime power, including ramified primes. -/

noncomputable section
namespace MovingPlane.Hecke
open Finset Transfer MeasureTheory Average
open scoped Classical ComplexConjugate
open WattProduct.Index
variable {i : Bool} {U : Strip} {a : Batch U i} {A D K V : ℕ+} {α Z : ℝ} {j : ℕ}

lemma endpoint_price {l : ℕ} (hp : Nat.Prime A.val) (hv : EndPoint A V l)
    (hl : l ≤ j) (hα : 0 ≤ α) (hg : Input a A α) (hz : Secured a A K V j Z) :
    score a K V (A^l) ≤ 192*((j:ℝ)+1)^3*(height A α j*Z) := by
  rcases hv with rfl|hv
  · rw [pow_zero]
    have h₁ : 1 ≤ ((j:ℝ)+1)^3 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    exact (one_price hz).trans (mul_le_mul
      ((by norm_num : (3:ℝ) ≤ 192).trans (le_mul_of_one_le_right (by norm_num) h₁))
      (le_mul_of_one_le_left hz.nn (height_one A hα j)) hz.nn (by positivity))
  have hz' : Secured a A K V l Z :=
    fun d k he hd => hz d k he (hd.trans (pow_dvd_pow A hl))
  refine (progression_price hp hv hα hg hz').trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hl) 1) 3) (by norm_num))
    (mul_le_mul_of_nonneg_right (height_le A hα hl) hz.nn)
    (mul_nonneg (zero_le_one.trans (height_one A hα l)) hz.nn) (by positivity)

theorem select_price (hp : Nat.Prime A.val) (hα : 0 ≤ α) (hg : Input a A α) 
    (K V : ℕ+) (j : ℕ) :
    ∃ F W : ℕ+, V=F*W ∧ F ∣ A^j ∧
      gain a (station K V) (A^j) ≤ 192*((j:ℝ)+1)^4 *
        (height A α j * factor K (A^j))*basisCost a A K W := by
  obtain ⟨F,W,hv,hf,l,hl,he,hs⟩ := choose_level a A K V hp j
  refine ⟨F,W,hv,hf,(score_bounds a (A^j) K V).1.trans (hs.trans ?_)⟩
  exact (endpoint_price hp he hl hα hg (Secured.level hp a K W j)).trans_eq (by ring)

theorem unconditional_prime {g : ℕ} {M : ℝ} (ha : a.Sparse g M) (hg : 0 < g) (hm : 0 ≤ M)
    (hp : Nat.Prime A.val) (K V : ℕ+) (j : ℕ) :
    ∃ F W : ℕ+, V=F*W ∧ F ∣ A^j ∧
      gain a (station K V) (A^j) ≤ 192*((j:ℝ)+1)^4 *
        (Real.sqrt (A^j).val * factor K (A^j))*basisCost a A K W := by
  rw [Real.sqrt_eq_rpow]
  exact select_price hp (by norm_num) (fun L _ => sparse_growth A ha hg hm L) K V j

end MovingPlane.Hecke
end
