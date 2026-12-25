import Mathlib

section
open Finset
open scoped BigOperators ComplexConjugate
namespace RoughKloosAux
noncomputable section
variable {m : ℕ} [NeZero m]

theorem algebra (y1 y2 z1 z2 : (ZMod m)ˣ)
    (hs : (y1 : ZMod m) + (y2 : ZMod m) = (z1 : ZMod m) + (z2 : ZMod m))
    (hi : ((y1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((y2⁻¹ : (ZMod m)ˣ) : ZMod m) =
          ((z1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((z2⁻¹ : (ZMod m)ˣ) : ZMod m)) :
        ((y1 : ZMod m) + (y2 : ZMod m)) * ((z1 : ZMod m) - (y1 : ZMod m)) *
          ((z1 : ZMod m) - (y2 : ZMod m)) = 0 := by
  have invpair (a b : (ZMod m)ˣ) :
      (((a⁻¹ : (ZMod m)ˣ):ZMod m) + ((b⁻¹ : (ZMod m)ˣ):ZMod m)) *
      (a:ZMod m)*(b:ZMod m) = (a:ZMod m)+(b:ZMod m) := by
    have ha : (a:ZMod m)*((a⁻¹:(ZMod m)ˣ):ZMod m)=1 := a.mul_inv
    have hb : (b:ZMod m)*((b⁻¹:(ZMod m)ˣ):ZMod m)=1 := b.mul_inv
    linear_combination (b:ZMod m)*ha+(a:ZMod m)*hb
  have e1 := invpair y1 y2
  have e2 := invpair z1 z2
  have hh : ((y1:ZMod m)+(y2:ZMod m)) *
    ((y1:ZMod m)*(y2:ZMod m)-(z1:ZMod m)*(z2:ZMod m))=0 := by
    linear_combination (z1:ZMod m)*(z2:ZMod m)*e1 -
      (y1:ZMod m)*(y2:ZMod m)*e2 +
      (y1:ZMod m)*(y2:ZMod m)*hs -
      (y1:ZMod m)*(y2:ZMod m)*(z1:ZMod m)*(z2:ZMod m)*hi
  calc
    _ = ((y1:ZMod m)+(y2:ZMod m)) *
      ((y1:ZMod m)*(y2:ZMod m)-(z1:ZMod m)*(z2:ZMod m)) := by
        rw [mul_assoc,show ((z1:ZMod m)-(y1:ZMod m))*((z1:ZMod m)-(y2:ZMod m)) =
            (y1:ZMod m)*(y2:ZMod m)-(z1:ZMod m)*(z2:ZMod m) by
          linear_combination -(z1:ZMod m)*hs]
    _ = 0 := hh

theorem fiber (u v w : ZMod m) :
    ((Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
          (fun t => t.1 + t.2.1 = u ∧ t.2.2 - t.1 = v ∧ t.2.2 - t.2.1 = w)).card ≤ 2 := by
  classical
  let S := (Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
          (fun t => t.1 + t.2.1 = u ∧ t.2.2 - t.1 = v ∧ t.2.2 - t.2.1 = w)
  change S.card ≤ 2
  rw [←card_range 2]
  apply card_le_card_of_injOn (fun t : ZMod m × ZMod m × ZMod m => 2*t.2.2.val/m)
  · intro t ht
    apply mem_range.mpr
    apply Nat.div_lt_of_lt_mul
    have := ZMod.val_lt t.2.2
    omega
  · intro t ht t' ht' eq
    have h := (mem_filter.mp ht).2
    have h' := (mem_filter.mp ht').2
    have sum2 (a b c : ZMod m) (h : a+b=u ∧ c-a=v ∧ c-b=w) : 2*c = u+v+w := by
      linear_combination h.1+h.2.1+h.2.2
    have ec : (2:ZMod m)*t.2.2 = 2*t'.2.2 :=
      (sum2 _ _ _ h).trans (sum2 _ _ _ h').symm
    have modc : (2*t.2.2.val) % m = (2*t'.2.2.val) % m := by
      have hh : ((2*t.2.2.val : ℕ):ZMod m) = ((2*t'.2.2.val : ℕ):ZMod m) := by
        simpa [Nat.cast_mul,ZMod.natCast_zmod_val] using ec
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hh
    have ev : t.2.2.val = t'.2.2.val := by
      have h1 := Nat.mod_add_div (2*t.2.2.val) m
      have h2 := Nat.mod_add_div (2*t'.2.2.val) m
      change 2*t.2.2.val/m = 2*t'.2.2.val/m at eq
      rw [eq,modc] at h1
      omega
    have cc : t.2.2 = t'.2.2 := ZMod.val_injective m ev
    have ca : t.1=t'.1 := by linear_combination -h.2.1+h'.2.1+cc
    have cb : t.2.1=t'.2.1 := by linear_combination -h.2.2+h'.2.2+cc
    exact Prod.ext ca (Prod.ext cb cc)


def divPairs (m : ℕ) := ((Nat.divisors m) ×ˢ (Nat.divisors m)).filter (fun t => t.1*t.2 ∣ m)
def zeroTriples (m : ℕ) [NeZero m] :=
  (Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter (fun t => t.1*t.2.1*t.2.2=0)

def divFiber (m : ℕ) [NeZero m] (d : ℕ × ℕ) :=
    (Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
      (fun t => d.1 ∣ t.1.val ∧ d.2 ∣ t.2.1.val ∧ (m/(d.1*d.2)) ∣ t.2.2.val)

theorem fiber_count (d : ℕ × ℕ) (hd : d ∈ divPairs m) :
    (divFiber m d).card ≤ m^2 := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h := mem_filter.mp hd
  have hD := mem_product.mp h.1
  have h1 := (Nat.mem_divisors.mp hD.1).1
  have h2 := (Nat.mem_divisors.mp hD.2).1
  let e := m/(d.1*d.2)
  have ed : e ∣ m := Nat.div_dvd_of_dvd h.2
  have ep : 0 < e := Nat.pos_of_dvd_of_pos ed hm
  have p1 := Nat.pos_of_dvd_of_pos h1 hm
  have p2 := Nat.pos_of_dvd_of_pos h2 hm
  have H : d.1*d.2*e=m := Nat.mul_div_cancel' h.2
  have hnum : (m/d.1)*(m/d.2)*(m/e)=m^2 := by
    apply Nat.mul_left_cancel hm
    calc
      _ = (d.1*d.2*e)*((m/d.1)*(m/d.2)*(m/e)) := by rw [H]
      _ = ((m/d.1)*d.1)*((m/d.2)*d.2)*((m/e)*e) := by ring
      _ = _ := by rw [Nat.div_mul_cancel h1,Nat.div_mul_cancel h2,Nat.div_mul_cancel ed]; ring
  have hc : (divFiber m d).card ≤
      (range (m/d.1) ×ˢ (range (m/d.2) ×ˢ range (m/e))).card := by
    apply card_le_card_of_injOn (fun t : ZMod m × ZMod m × ZMod m =>
      (t.1.val/d.1,t.2.1.val/d.2,t.2.2.val/e))
    · intro t ht
      have hq := (mem_filter.mp ht).2
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩
      · apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_div_cancel' h1]
        exact ZMod.val_lt _
      · apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_div_cancel' h2]
        exact ZMod.val_lt _
      · apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_div_cancel' ed]
        exact ZMod.val_lt _
    · intro t ht s hs eq
      have ht' := (mem_filter.mp ht).2
      have hs' := (mem_filter.mp hs).2
      have a : t.1.val/d.1=s.1.val/d.1 := congrArg Prod.fst eq
      have b : t.2.1.val/d.2=s.2.1.val/d.2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) eq
      have c : t.2.2.val/e=s.2.2.val/e := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) eq
      have ea := congrArg (· * d.1) a
      have eb := congrArg (· * d.2) b
      have ec := congrArg (· * e) c
      rw [Nat.div_mul_cancel ht'.1,Nat.div_mul_cancel hs'.1] at ea
      rw [Nat.div_mul_cancel ht'.2.1,Nat.div_mul_cancel hs'.2.1] at eb
      rw [Nat.div_mul_cancel ht'.2.2,Nat.div_mul_cancel hs'.2.2] at ec
      exact Prod.ext (ZMod.val_injective m ea) (Prod.ext (ZMod.val_injective m eb) (ZMod.val_injective m ec))
  simpa [card_product,card_range,←mul_assoc,hnum] using hc

theorem zero_count :
    (zeroTriples m).card ≤ m^2*(divPairs m).card := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have sub : zeroTriples m ⊆ (divPairs m).biUnion (divFiber m) := by
    intro t ht
    have hh := (mem_filter.mp ht).2
    have hz : ((t.1.val*t.2.1.val*t.2.2.val:ℕ):ZMod m)=0 := by
      simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using hh
    have hd := (ZMod.natCast_eq_zero_iff _ m).mp hz
    obtain ⟨d,d3,hab,hc,H⟩ := Nat.dvd_mul.mp hd
    obtain ⟨d1,d2,ha,hb,H'⟩ := Nat.dvd_mul.mp hab
    have Hm : d1*d2*d3=m := by rw [H',H]
    have hdd : d1*d2 ∣ m := ⟨d3,Hm.symm⟩
    have hd1 : d1 ∣ m := (Nat.dvd_mul_right _ _).trans hdd
    have hd2 : d2 ∣ m := (Nat.dvd_mul_left _ _).trans hdd
    have hn : d1*d2 ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdd hm)
    have Hq : m/(d1*d2)=d3 := by rw [←Hm,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]
    apply mem_biUnion.mpr
    refine ⟨(d1,d2),mem_filter.mpr ⟨mem_product.mpr ⟨
      Nat.mem_divisors.mpr ⟨hd1,NeZero.ne m⟩,
      Nat.mem_divisors.mpr ⟨hd2,NeZero.ne m⟩⟩,hdd⟩,?_⟩
    apply mem_filter.mpr
    change _ ∧ d1 ∣ t.1.val ∧ d2 ∣ t.2.1.val ∧ m/(d1*d2) ∣ t.2.2.val
    exact ⟨mem_univ _,ha,hb,Hq.symm ▸ hc⟩
  calc
    _ ≤ ((divPairs m).biUnion (divFiber m)).card := card_le_card sub
    _ ≤ ∑ d ∈ divPairs m, (divFiber m d).card := card_biUnion_le
    _ ≤ ∑ d ∈ divPairs m, m^2 := sum_le_sum fun d hd => fiber_count d hd
    _ = _ := by simp [mul_comm]


abbrev U (m : ℕ) := (ZMod m)ˣ
abbrev Quad (m : ℕ) := U m × U m × U m × U m

def A (q : Quad m) : ZMod m :=
  (q.1:ZMod m)+(q.2.1:ZMod m)-((q.2.2.1:ZMod m)+(q.2.2.2:ZMod m))
def G (q : Quad m) : ZMod m :=
  ((q.1⁻¹:U m):ZMod m)+((q.2.1⁻¹:U m):ZMod m)-
      (((q.2.2.1⁻¹:U m):ZMod m)+((q.2.2.2⁻¹:U m):ZMod m))

def goodQuad (m : ℕ) [NeZero m] :=
  (Finset.univ : Finset (Quad m)).filter (fun q => A q=0 ∧ G q=0)

def Qmap (q : Quad m) : ZMod m × ZMod m × ZMod m :=
  ((q.1:ZMod m)+(q.2.1:ZMod m),(q.2.2.1:ZMod m)-(q.1:ZMod m),
    (q.2.2.1:ZMod m)-(q.2.1:ZMod m))

def Qfiber (m : ℕ) [NeZero m] (x : ZMod m × ZMod m × ZMod m) :=
  (goodQuad m).filter (fun q => Qmap q=x)

theorem qmap_good (q : Quad m) (hq : q ∈ goodQuad m) : Qmap q ∈ zeroTriples m := by
  have h := (mem_filter.mp hq).2
  apply mem_filter.mpr
  exact ⟨mem_univ _,algebra _ _ _ _ (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)⟩

theorem qfiber_bound (x : ZMod m × ZMod m × ZMod m) : (Qfiber m x).card ≤ 2 := by
  classical
  apply le_trans (b:=((Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
          (fun t => t.1 + t.2.1 = x.1 ∧ t.2.2 - t.1 = x.2.1 ∧ t.2.2 - t.2.1 = x.2.2)).card)
    ?_ (fiber x.1 x.2.1 x.2.2)
  apply card_le_card_of_injOn (fun q : Quad m =>
    ((q.1:ZMod m),(q.2.1:ZMod m),(q.2.2.1:ZMod m)))
  · intro q hq
    have e := (mem_filter.mp hq).2
    apply mem_filter.mpr
    exact ⟨mem_univ _,congrArg Prod.fst e,congrArg (fun t => t.2.1) e, congrArg (fun t => t.2.2) e⟩
  · intro q hq s hs e
    have hq' := (mem_filter.mp (mem_filter.mp hq).1).2.1
    have hs' := (mem_filter.mp (mem_filter.mp hs).1).2.1
    have a : (q.1:ZMod m)=(s.1:ZMod m) := congrArg Prod.fst e
    have b : (q.2.1:ZMod m)=(s.2.1:ZMod m) := congrArg (fun t : ZMod m × ZMod m × ZMod m => t.2.1) e
    have c : (q.2.2.1:ZMod m)=(s.2.2.1:ZMod m) := congrArg (fun t : ZMod m × ZMod m × ZMod m => t.2.2) e
    have d : (q.2.2.2:ZMod m)=(s.2.2.2:ZMod m) := by
      unfold A at hq' hs'
      linear_combination -hq'+hs'+a+b-c
    exact Prod.ext (Units.ext a) (Prod.ext (Units.ext b) (Prod.ext (Units.ext c) (Units.ext d)))

theorem good_count : (goodQuad m).card ≤ 2*m^2*(divPairs m).card := by
  classical
  have sub : goodQuad m ⊆ (zeroTriples m).biUnion (Qfiber m) := by
    intro q hq
    exact mem_biUnion.mpr ⟨Qmap q,qmap_good q hq,mem_filter.mpr ⟨hq,rfl⟩⟩
  calc
    _ ≤ ((zeroTriples m).biUnion (Qfiber m)).card := card_le_card sub
    _ ≤ ∑ x ∈ zeroTriples m, (Qfiber m x).card := card_biUnion_le
    _ ≤ ∑ x ∈ zeroTriples m, 2 := sum_le_sum fun x _ => qfiber_bound x
    _ = 2*(zeroTriples m).card := by simp [mul_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 zero_count


noncomputable def K (h k : ZMod m) : ℂ :=
  ∑ y : U m, ZMod.stdAddChar (h*(y:ZMod m)+k*((y⁻¹:U m):ZMod m))

theorem K_exp (h k : ZMod m) :
    K h k = ∑ y : U m, Complex.exp (2 * Real.pi * Complex.I *
    ((((h * (y : ZMod m) + k * ((y⁻¹ : U m) : ZMod m)).val : ℕ) : ℂ) / (m : ℂ))) := by
  unfold K
  refine sum_congr rfl fun y _ => ?_
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  congr 1
  ring

theorem norm_four (z : ℂ) :
    ‖z‖^4 = (z*z*(starRingEnd ℂ) z*(starRingEnd ℂ) z).re := by
  have e : z*z*(starRingEnd ℂ) z*(starRingEnd ℂ) z = ((‖z‖^4:ℝ):ℂ) := by
    calc
      _ = (z*(starRingEnd ℂ) z)^2 := by ring
      _ = _ := by rw [Complex.mul_conj']; push_cast; ring
  rw [e]
  rfl

theorem expand (h k : ZMod m) :
    ‖K h k‖^4 =
      (∑ q : Quad m, ZMod.stdAddChar (h*(-A q)+k*(-G q))).re := by
  rw [norm_four]
  apply congrArg Complex.re
  simp only [K,map_sum,sum_mul,mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y1 _
  apply sum_congr rfl
  intro y2 _
  apply sum_congr rfl
  intro z1 _
  apply sum_congr rfl
  intro z2 _
  simp only [A,G,←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul]
  congr 1
  ring

theorem ortho (t : ZMod m) :
    (∑ i : ZMod m, ZMod.stdAddChar (t*i)) = if t=0 then (m:ℂ) else 0 := by
  split_ifs with h
  · simp only [h,zero_mul,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

theorem ortho_pair (q : Quad m) :
    (∑ h : ZMod m, ∑ k : ZMod m, ZMod.stdAddChar (h*(-A q)+k*(-G q))) =
    if A q=0 ∧ G q=0 then (m:ℂ)^2 else 0 := by
  have e : (∑ h : ZMod m, ∑ k : ZMod m, ZMod.stdAddChar (h*(-A q)+k*(-G q))) =
      (∑ h : ZMod m, ZMod.stdAddChar ((-A q)*h))*(∑ k : ZMod m, ZMod.stdAddChar ((-G q)*k)) := by
    simp only [AddChar.map_add_eq_mul]
    rw [sum_mul]
    apply sum_congr rfl
    intro h _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_comm h,mul_comm k]
  rw [e,ortho,ortho]
  by_cases ha : A q=0 <;> by_cases hb : G q=0 <;> simp [ha,hb,pow_two]

theorem moment_exact :
    (∑ h : ZMod m, ∑ k : ZMod m, ‖K h k‖^4) = (m:ℝ)^2*(goodQuad m).card := by
  classical
  have hstart : (∑ h : ZMod m, ∑ k : ZMod m, ‖K h k‖^4) =
      (∑ h : ZMod m, ∑ k : ZMod m, ∑ q : Quad m, ZMod.stdAddChar (h*(-A q)+k*(-G q))).re := by
    simp only [expand,Complex.re_sum]
  rw [hstart]
  have e : (∑ h : ZMod m, ∑ k : ZMod m, ∑ q : Quad m, ZMod.stdAddChar (h*(-A q)+k*(-G q))) =
      ∑ q : Quad m, ∑ h : ZMod m, ∑ k : ZMod m, ZMod.stdAddChar (h*(-A q)+k*(-G q)) := by
    calc
      _ = ∑ h : ZMod m, ∑ q : Quad m, ∑ k : ZMod m, ZMod.stdAddChar (h*(-A q)+k*(-G q)) :=
        sum_congr rfl fun h _ => sum_comm
      _ = _ := sum_comm
  rw [e]
  simp_rw [ortho_pair]
  rw [←sum_filter]
  change ((∑ q ∈ goodQuad m, (m:ℂ)^2)).re = _
  rw [sum_const,nsmul_eq_mul]
  norm_num [Complex.mul_re,pow_two]
  <;> ring

theorem fourth :
    (∑ h : ZMod m, ∑ k : ZMod m, ‖K h k‖^4) ≤
      2*(m:ℝ)^4*((divPairs m).card:ℝ) := by
  rw [moment_exact]
  have h : ((goodQuad m).card:ℝ) ≤ 2*(m:ℝ)^2*((divPairs m).card:ℝ) := by
    exact_mod_cast (good_count (m:=m))
  calc
    _ ≤ (m:ℝ)^2*(2*(m:ℝ)^2*((divPairs m).card:ℝ)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

theorem scaling (h k : ZMod m) (s : U m) :
    K (h*(s:ZMod m)) (k*((s⁻¹:U m):ZMod m)) = K h k := by
  unfold K
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun y => ?_
  congr 1
  change h*(s:ZMod m)*(y:ZMod m)+k*((s⁻¹:U m):ZMod m)*((y⁻¹:U m):ZMod m) =
    h*((s*y:U m):ZMod m)+k*(((s*y)⁻¹:U m):ZMod m)
  simp only [Units.val_mul,mul_inv_rev]
  ring


theorem gcd_ann (a b : ℕ) (x : ZMod m)
    (ha : (a:ZMod m)*x=0) (hb : (b:ZMod m)*x=0) :
    ((a.gcd b:ℕ):ZMod m)*x=0 := by
  have h := congrArg (Int.castRingHom (ZMod m)) (Nat.gcd_eq_gcd_ab a b)
  change (((a.gcd b:ℕ):ℤ):ZMod m) = (((a:ℤ)*a.gcdA b+(b:ℤ)*a.gcdB b:ℤ):ZMod m) at h
  push_cast at h
  rw [h]
  linear_combination ((a.gcdA b:ℤ):ZMod m)*ha+((a.gcdB b:ℤ):ZMod m)*hb

theorem orbit (h k : ZMod m) :
    let g : ℕ := Nat.gcd (Nat.gcd h.val k.val) m
    ‖K h k‖^4*(Nat.totient (m/g):ℝ) ≤ 2*(m:ℝ)^4*((divPairs m).card:ℝ) := by
  classical
  dsimp only
  let g := Nat.gcd (Nat.gcd h.val k.val) m
  let d := m/g
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hg : g ∣ m := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.pos_of_dvd_of_pos hg hm
  have hd : d ∣ m := Nat.div_dvd_of_dvd hg
  have dp : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  letI : NeZero d := ⟨dp.ne'⟩
  have ge : g*d=m := Nat.mul_div_cancel' hg
  have surj := ZMod.unitsMap_surjective hd
  let lift : U d → U m := Function.surjInv surj
  have inv : Function.RightInverse lift (ZMod.unitsMap hd) := Function.rightInverse_surjInv surj
  let f : U d → ZMod m × ZMod m := fun s =>
    (h*(lift s:ZMod m),k*(((lift s)⁻¹:U m):ZMod m))
  have inj : Function.Injective f := by
    intro a b eq
    let s := lift a
    let t := lift b
    have hh : h*(s:ZMod m)=h*(t:ZMod m) := congrArg Prod.fst eq
    have hk : k*((s⁻¹:U m):ZMod m)=k*((t⁻¹:U m):ZMod m) := congrArg Prod.snd eq
    let δ := (s:ZMod m)-(t:ZMod m)
    have hs : (s:ZMod m)*((s⁻¹:U m):ZMod m)=1 := s.mul_inv
    have ht : (t:ZMod m)*((t⁻¹:U m):ZMod m)=1 := t.mul_inv
    have ha : h*δ=0 := by unfold δ; linear_combination hh
    have hb : k*δ=0 := by
      unfold δ
      linear_combination -(s:ZMod m)*(t:ZMod m)*hk + k*(t:ZMod m)*hs-k*(s:ZMod m)*ht
    have e1 : ((Nat.gcd h.val k.val:ℕ):ZMod m)*δ=0 :=
      gcd_ann _ _ _ (by simpa only [ZMod.natCast_zmod_val] using ha)
        (by simpa only [ZMod.natCast_zmod_val] using hb)
    have e2 : (g:ZMod m)*δ=0 := gcd_ann _ _ _ e1 (by simp)
    have iz : (((g:ℤ)*(((s:ZMod m).val:ℤ)-((t:ZMod m).val:ℤ)):ℤ):ZMod m)=0 := by
      push_cast
      simpa only [ZMod.natCast_zmod_val,δ] using e2
    have dd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp iz
    have ge' : (m:ℤ)=(g:ℤ)*(d:ℤ) := by exact_mod_cast ge.symm
    rw [ge'] at dd
    have dd' := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast gp.ne' : (g:ℤ) ≠ 0) dd
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr dd'
    have ee : (((s:ZMod m).val:ℕ):ZMod d) = (((t:ZMod m).val:ℕ):ZMod d) := by
      apply sub_eq_zero.mp
      push_cast at zz
      exact zz
    have em : ZMod.unitsMap hd s = ZMod.unitsMap hd t := by
      apply Units.ext
      rw [ZMod.unitsMap_val,ZMod.unitsMap_val,ZMod.cast_eq_val,ZMod.cast_eq_val]
      exact ee
    exact (inv a).symm.trans (em.trans (inv b))
  let R := (Finset.univ : Finset (U d)).image f
  have e : (∑ x ∈ R, ‖K x.1 x.2‖^4) =
      ‖K h k‖^4*(Nat.totient d:ℝ) := by
    dsimp only [R]
    rw [sum_image inj.injOn]
    simp only [f,scaling,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    ring
  have hh : (∑ x ∈ R, ‖K x.1 x.2‖^4) ≤
      ∑ x : ZMod m × ZMod m, ‖K x.1 x.2‖^4 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [e,Fintype.sum_prod_type] at hh
  exact hh.trans fourth

end
end RoughKloosAux
end

section
open Finset ArithmeticFunction
namespace RoughEulerAverageAux
noncomputable def coeff (l : ℕ) : ℝ := ((ArithmeticFunction.moebius l : ℤ):ℝ)/(l:ℝ)

lemma count_bound (S X u0 l : ℕ) (hS : 1 ≤ S) (hl : 1 ≤ l)
    (hcop : l.Coprime S) :
    |(((Icc 1 X).filter (fun u => u % S=u0 % S ∧ l∣u)).card:ℝ) -
      (X:ℝ)/((l:ℝ)*(S:ℝ))| ≤ 1 := by
  classical
  let M := l*S
  have hM : 0 < M := Nat.mul_pos (by omega) (by omega)
  obtain ⟨c,hc1,hc2⟩ := Nat.chineseRemainder hcop 0 u0
  let r := c+M-1
  have hr : r+1 = c+M := by dsimp [r]; omega
  have hm : (c+M) ≡ c [MOD M] := by
    change (c+M) % M = c % M
    exact Nat.add_mod_right _ _
  have hcond (u : ℕ) :
      (u % S=u0 % S ∧ l∣u) ↔ Nat.ModEq M u c := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    constructor
    · rintro ⟨hs,hd⟩
      exact ⟨(Nat.modEq_zero_iff_dvd.mpr hd).trans hc1.symm,
        (show Nat.ModEq S u u0 from hs).trans hc2.symm⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h2.trans hc2,Nat.modEq_zero_iff_dvd.mp (h1.trans hc1)⟩
  have hsuc (v : ℕ) : Nat.ModEq M (v+1) c ↔ Nat.ModEq M v r := by
    constructor
    · intro h
      have hh : (v+1) ≡ (r+1) [MOD M] := h.trans (hr.symm ▸ hm.symm)
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hh
    · intro h
      have hh := h.add_right 1
      rw [hr] at hh
      exact hh.trans hm
  have hcard :
      ((Icc 1 X).filter (fun u => u % S=u0 % S ∧ l∣u)).card =
        ((range X).filter (fun v => Nat.ModEq M v r)).card := by
    apply card_bij (fun u _ => u-1)
    · intro u hu
      obtain ⟨hh,hp⟩ := mem_filter.mp hu
      obtain ⟨h1,h2⟩ := mem_Icc.mp hh
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      apply (hsuc (u-1)).mp
      rw [Nat.sub_add_cancel h1]
      exact (hcond u).mp hp
    · intro u hu v hv e
      have hu1 := (mem_Icc.mp (mem_filter.mp hu).1).1
      have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
      omega
    · intro v hv
      obtain ⟨hh,hp⟩ := mem_filter.mp hv
      have hlt := mem_range.mp hh
      refine ⟨v+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        (hcond (v+1)).mpr ((hsuc v).mpr hp)⟩,by omega⟩
  have hcount := Nat.count_modEq_card X hM r
  rw [Nat.count_eq_card_filter_range] at hcount
  rw [hcard,hcount]
  have hq : ((X/M : ℕ):ℝ) ≤ (X:ℝ)/(M:ℝ) := Nat.cast_div_le
  have hq' : (X:ℝ)/(M:ℝ) < ((X/M : ℕ):ℝ)+1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hM)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self (X/M))
  have hcast : (M:ℝ) = (l:ℝ)*(S:ℝ) := by simp [M]
  rw [← hcast]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

end RoughEulerAverageAux


namespace RoughEulerAverageAux
noncomputable def invCoprime (S : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun l => if l.Coprime S then 1/(l:ℝ) else 0, by simp⟩

private lemma invCoprime_mult (S : ℕ) : (invCoprime S).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [invCoprime],?_⟩
  intro m n hm hn _
  change (if (m*n).Coprime S then 1/((m*n:ℕ):ℝ) else 0) =
      (if m.Coprime S then 1/(m:ℝ) else 0)*(if n.Coprime S then 1/(n:ℝ) else 0)
  by_cases h1 : m.Coprime S
  · by_cases h2 : n.Coprime S
    · rw [ite_eq_left (h1.mul_left h2),ite_eq_left h1,ite_eq_left h2]
      simp [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,mul_comm]
    · have h12 : ¬ (m*n).Coprime S := fun h => h2 (Nat.coprime_mul_iff_left.mp h).2
      rw [ite_eq_right h12,ite_eq_left h1,ite_eq_right h2,mul_zero]
  · have h12 : ¬ (m*n).Coprime S := fun h => h1 (Nat.coprime_mul_iff_left.mp h).1
    rw [ite_eq_right h12,ite_eq_right h1,zero_mul]

lemma expansion (S u : ℕ) (hu : 0 < u) :
    (∏ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ S), (1-(1:ℝ)/(p:ℝ))) =
      ∑ l ∈ u.divisors.filter (fun l => Nat.Coprime l S), coeff l := by
  classical
  rw [prod_filter]
  have e : (∏ p ∈ u.primeFactors, (if ¬p ∣ S then (1-(1:ℝ)/(p:ℝ)) else 1)) =
      ∏ p ∈ u.primeFactors, (1-(invCoprime S) p) := by
    apply prod_congr rfl
    intro p hp
    have h := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd (n := S)
    change (if ¬ p∣S then (1-(1:ℝ)/(p:ℝ)) else 1) =
      1-(if p.Coprime S then 1/(p:ℝ) else 0)
    by_cases hd : p∣S
    · have hn : ¬ p.Coprime S := fun h' => (h.mp h') hd
      rw [ite_eq_right (not_not_intro hd),ite_eq_right hn,sub_zero]
    · rw [ite_eq_left hd,ite_eq_left (h.mpr hd)]
  rw [e,(invCoprime_mult S).prodPrimeFactors_one_sub (invCoprime S) hu.ne',sum_filter]
  apply sum_congr rfl
  intro l hl
  change ((ArithmeticFunction.moebius l:ℤ):ℝ) * (if l.Coprime S then 1/(l:ℝ) else 0) =
      if l.Coprime S then coeff l else 0
  split <;> simp [coeff,div_eq_mul_inv]

lemma abs_coeff (l : ℕ) : |coeff l| ≤ 1/(l:ℝ) := by
  have h : |((ArithmeticFunction.moebius l : ℤ):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=l))
  have hnon : 0 ≤ (l:ℝ) := Nat.cast_nonneg l
  rw [coeff,abs_div,abs_of_nonneg hnon]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem bound :
    ∀ S X u0 : ℕ, 1 ≤ S → 1 ≤ X →
      |(∑ u ∈ (Finset.Icc 1 X).filter (fun u => u % S = u0 % S),
        ∏ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ S), (1-(1:ℝ)/(p:ℝ))) -
        ((X:ℝ)/(S:ℝ))*(∑ l ∈ (Finset.Icc 1 X).filter (fun l => Nat.Coprime l S),
          ((ArithmeticFunction.moebius l:ℤ):ℝ)/(l:ℝ)^2)| ≤
          ∑ l ∈ Finset.Icc 1 X,(1:ℝ)/(l:ℝ) := by
  classical
  intro S X u0 hS hX
  let U := (Icc 1 X).filter (fun u => u % S=u0 % S)
  let L := (Icc 1 X).filter (fun l => l.Coprime S)
  let C (l : ℕ) : ℝ := (((Icc 1 X).filter (fun u => u % S=u0 % S ∧ l∣u)).card:ℝ)
  have eqset (u : ℕ) (hu : u ∈ U) :
      u.divisors.filter (fun l => l.Coprime S) = L.filter (fun l => l∣u) := by
    ext l
    obtain ⟨hu1,hu2⟩ := mem_Icc.mp (mem_filter.mp hu).1
    simp only [mem_filter,Nat.mem_divisors,L,mem_Icc]
    constructor
    · rintro ⟨⟨hd,h0⟩,hc⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hu2⟩,hc⟩,hd⟩
    · rintro ⟨⟨_,hc⟩,hd⟩
      exact ⟨⟨hd,by omega⟩,hc⟩
  have hsum : (∑ u ∈ U, ∏ p ∈ u.primeFactors.filter (fun p => ¬ p∣S), (1-(1:ℝ)/(p:ℝ))) =
      ∑ l ∈ L, C l*coeff l := by
    calc
      _ = ∑ u ∈ U,∑ l ∈ L, if l∣u then coeff l else 0 := by
        apply sum_congr rfl
        intro u hu
        have h := (mem_Icc.mp (mem_filter.mp hu).1).1
        rw [expansion S u (by omega),eqset u hu,sum_filter]
      _ = ∑ l ∈ L,∑ u ∈ U, if l∣u then coeff l else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro l hl
        rw [← sum_filter, sum_const,nsmul_eq_mul]
        have e : U.filter (fun u => l∣u) = (Icc 1 X).filter (fun u => u % S=u0 % S ∧ l∣u) := by
          simp [U,filter_filter]
        rw [e]
  have hmain : ((X:ℝ)/(S:ℝ))*(∑ l ∈ L, ((ArithmeticFunction.moebius l:ℤ):ℝ)/(l:ℝ)^2) =
      ∑ l ∈ L, ((X:ℝ)/((l:ℝ)*(S:ℝ)))*coeff l := by
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    dsimp [coeff]
    ring
  change |(∑ u ∈ U, ∏ p ∈ u.primeFactors.filter (fun p => ¬ p∣S), (1-(1:ℝ)/(p:ℝ))) -
    ((X:ℝ)/(S:ℝ)) * (∑ l ∈ L, ((ArithmeticFunction.moebius l:ℤ):ℝ)/(l:ℝ)^2)| ≤ _
  rw [hsum,hmain,← sum_sub_distrib]
  calc
    _ ≤ ∑ l ∈ L,|C l*coeff l - ((X:ℝ)/((l:ℝ)*(S:ℝ)))*coeff l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ L,1/(l:ℝ) := by
      apply sum_le_sum
      intro l hl
      obtain ⟨hl1,hl2⟩ := mem_Icc.mp (mem_filter.mp hl).1
      have hcop := (mem_filter.mp hl).2
      rw [← sub_mul,abs_mul]
      have hc : |C l - (X:ℝ)/((l:ℝ)*(S:ℝ))| ≤ 1 := count_bound S X u0 l hS hl1 hcop
      exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (by rw [one_mul]; exact abs_coeff l)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)


end RoughEulerAverageAux
end

section
open Finset Matrix
namespace RoughSL2Aux
abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod n)

private noncomputable def crtSL {m n : ℕ} (h : m.Coprime n) : SL (m*n) ≃ SL m × SL n := by
  let e := ZMod.chineseRemainder h
  let f (A : SL (m*n)) : Matrix (Fin 2) (Fin 2) (ZMod m) :=
    fun i j => (e (A.val i j)).1
  let g (A : SL (m*n)) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
    fun i j => (e (A.val i j)).2
  have hf (A : SL (m*n)) : (f A).det = 1 := by
    have he := congrArg e A.property
    rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,map_one] at he
    have hh := congrArg Prod.fst he
    rw [Matrix.det_fin_two]
    exact hh
  have hg (A : SL (m*n)) : (g A).det = 1 := by
    have he := congrArg e A.property
    rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,map_one] at he
    have hh := congrArg Prod.snd he
    rw [Matrix.det_fin_two]
    exact hh
  let k (A : SL m × SL n) : Matrix (Fin 2) (Fin 2) (ZMod (m*n)) :=
    fun i j => e.symm (A.1.val i j,A.2.val i j)
  have hk (A : SL m × SL n) : (k A).det = 1 := by
    apply e.injective
    rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,map_one]
    have eq (i j : Fin 2) : e (k A i j) = (A.1.val i j,A.2.val i j) :=
      e.apply_symm_apply _
    simp only [eq]
    apply Prod.ext
    · exact (Matrix.det_fin_two A.1.val).symm.trans A.1.property
    · exact (Matrix.det_fin_two A.2.val).symm.trans A.2.property
  refine ⟨fun A => (⟨f A,hf A⟩,⟨g A,hg A⟩),fun A => ⟨k A,hk A⟩,?_,?_⟩
  · intro A
    apply Subtype.ext
    ext i j
    exact e.symm_apply_apply _
  · intro A
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      exact congrArg Prod.fst (e.apply_symm_apply (A.1.val i j,A.2.val i j))
    · apply Subtype.ext
      ext i j
      exact congrArg Prod.snd (e.apply_symm_apply (A.1.val i j,A.2.val i j))

lemma crt_card {m n : ℕ} (h : m.Coprime n) :
    Nat.card (SL (m*n)) = Nat.card (SL m)*Nat.card (SL n) := by
  rw [Nat.card_congr (crtSL h),Nat.card_prod]

lemma prime_card (p : ℕ) (hp : p.Prime) :
    (Nat.card (SL p):ℝ) = (p:ℝ)^3*(1-1/(p:ℝ)^2) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := Matrix.card_SL_mul_card_units (n := Fin 2) (R := ZMod p)
  rw [Matrix.card_GL_field 2 (𝔽 := ZMod p),Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
    ZMod.card_units, ZMod.card, Fin.prod_univ_two] at h
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one] at h
  change Nat.card (SL p)*(p-1) = (p^2-1)*(p^2-p) at h
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 1 < p := hp.one_lt
  have hcast : (Nat.card (SL p):ℝ)*((p:ℝ)-1) =
      ((p:ℝ)^2-1)*((p:ℝ)^2-p) := by
    have h1 : 1 ≤ p^2 := by nlinarith
    have h2 : p ≤ p^2 := by nlinarith
    have e := congrArg (fun n : ℕ => (n:ℝ)) h
    simpa only [Nat.cast_mul,Nat.cast_sub hp1,Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_pow,Nat.cast_one] using e
  have hp0 : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have hp' : (1:ℝ)<p := by exact_mod_cast hp2
  have hfac : ((p:ℝ)^3*(1-1/(p:ℝ)^2))*((p:ℝ)-1) =
      ((p:ℝ)^2-1)*((p:ℝ)^2-p) := by
    field_simp [hp0.ne']
  apply (mul_right_cancel₀ (show (p:ℝ)-1 ≠0 by linarith))
  exact hcast.trans hfac.symm

lemma one_card : Nat.card (SL 1) = 1 := by
  letI : Subsingleton (SL 1) := by
    change Subsingleton {M : Matrix (Fin 2) (Fin 2) (ZMod 1) // M.det=1}
    infer_instance
  letI : Unique (SL 1) := uniqueOfSubsingleton ⟨1,by simp⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_unique

theorem real_card (S : ℕ) (hs : Squarefree S) :
    (Nat.card (SL S):ℝ) = (S:ℝ)^3*∏ p ∈ S.primeFactors,(1-(1:ℝ)/(p:ℝ)^2) := by
  induction S using Nat.recOnPosPrimePosCoprime with
  | zero => exact False.elim (hs.ne_zero rfl)
  | one => simp only [one_card,Nat.cast_one,one_pow,Nat.primeFactors_one,Finset.prod_empty,mul_one]
  | prime_pow p n hp hn =>
    have he : n=1 := ((Nat.squarefree_pow_iff hp.ne_one hn.ne').mp hs).2
    subst n
    simpa [hp.primeFactors] using prime_card p hp
  | coprime a b ha hb hc ia ib =>
    obtain ⟨hsa,hsb⟩ := (Nat.squarefree_mul hc).mp hs
    rw [crt_card hc, Nat.cast_mul, ia hsa, ib hsb, Nat.primeFactors_mul (by omega) (by omega),
      prod_union hc.disjoint_primeFactors]
    push_cast
    ring

theorem bound :
    ∀ (S : ℕ) [NeZero S], Squarefree S →
      (((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod S))).filter (fun M => M.det=1)).card : ℝ) =
        (S:ℝ)^3 * ∏ p ∈ S.primeFactors, (1-(1:ℝ)/(p:ℝ)^2) := by
  intro S _ hs
  have h : Nat.card (SL S) = ((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod S))).filter (fun M => M.det=1)).card := by
    change Nat.card { M : Matrix (Fin 2) (Fin 2) (ZMod S) // M.det = 1 } = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← h]
  exact real_card S hs


end RoughSL2Aux
end

section
namespace RoughCRTDetAux

theorem avoid (S u u0 c0 v0 d0 x d : ℕ) [NeZero S]
    (hdet : (u0:ZMod S)*(d0:ZMod S)-(c0:ZMod S)*(v0:ZMod S)=1)
    (hu : (u:ZMod S)=(u0:ZMod S))
    (hx : (x:ZMod S)=(c0:ZMod S)) (hdu : d ∣ u) (hdx : d ∣ x) :
    d.Coprime S := by
  let g := d.gcd S
  have hgS : g ∣ S := Nat.gcd_dvd_right _ _
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have gp : 0 < g := Nat.pos_of_dvd_of_pos hgS (Nat.pos_of_ne_zero (NeZero.ne S))
  letI : NeZero g := ⟨gp.ne'⟩
  let f := ZMod.castHom hgS (ZMod g)
  have h1 := congrArg f hdet
  have h2 := congrArg f hu
  have h3 := congrArg f hx
  simp only [map_sub,map_mul,map_natCast,map_one] at h1 h2 h3
  have hu' : (u:ZMod g)=0 := (ZMod.natCast_eq_zero_iff u g).mpr (hgd.trans hdu)
  have hx' : (x:ZMod g)=0 := (ZMod.natCast_eq_zero_iff x g).mpr (hgd.trans hdx)
  have hu0 : (u0:ZMod g)=0 := h2.symm.trans hu'
  have hc0 : (c0:ZMod g)=0 := h3.symm.trans hx'
  rw [hu0,hc0,zero_mul,zero_mul,sub_zero] at h1
  have hdiv : g ∣ 1 := (ZMod.natCast_eq_zero_iff 1 g).mp (by simpa using h1.symm)
  exact Nat.dvd_one.mp hdiv

end RoughCRTDetAux
end

section
open Finset ArithmeticFunction
namespace RoughCRTCountAux

lemma castHom_val {m n : ℕ} [NeZero n] (h : m ∣ n) (x : ZMod n) :
    ZMod.castHom h (ZMod m) x = (x.val:ZMod m) := by
  rw [← map_natCast (ZMod.castHom h (ZMod m)), ZMod.natCast_zmod_val]

private lemma exact_residues (u S c d : ℕ) (hu : 0 < u) (hS : 0 < S)
    (hd : d ∣ u) (hc : d.Coprime S) :
    ((range (u*S)).filter (fun x : ℕ => (x:ZMod S)=(c:ZMod S) ∧ d ∣ x)).card = u/d := by
  classical
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hu
  have hm : 0 < d*S := Nat.mul_pos hd0 hS
  obtain ⟨r,hrd,hrS⟩ := Nat.chineseRemainder hc 0 c
  have he : (range (u*S)).filter (fun x : ℕ => (x:ZMod S)=(c:ZMod S) ∧ d ∣ x) =
      (range (u*S)).filter (fun x => Nat.ModEq (d*S) x r) := by
    ext x
    simp only [mem_filter]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    constructor
    · rintro ⟨hx,h1,h2⟩
      exact ⟨hx,(Nat.modEq_zero_iff_dvd.mpr h2).trans hrd.symm,
        ((ZMod.natCast_eq_natCast_iff x c S).mp h1).trans hrS.symm⟩
    · rintro ⟨hx,h1,h2⟩
      exact ⟨hx,(ZMod.natCast_eq_natCast_iff x c S).mpr (h2.trans hrS),Nat.modEq_zero_iff_dvd.mp (h1.trans hrd)⟩
  rw [he,← Nat.count_eq_card_filter_range,Nat.count_modEq_card _ hm]
  have hmdiv : d*S ∣ u*S := Nat.mul_dvd_mul_right hd S
  rw [Nat.mod_eq_zero_of_dvd hmdiv,ite_eq_right (Nat.not_lt_zero _),add_zero]
  exact Nat.mul_div_mul_right u d hS

private lemma coprime_indicator (x u : ℕ) (hu : 0 < u) :
    (if x.Coprime u then (1:ℝ) else 0) =
      ∑ d ∈ u.divisors.filter (fun d => d ∣ x), ((ArithmeticFunction.moebius d:ℤ):ℝ) := by
  classical
  have hs : u.divisors.filter (fun d => d ∣ x) = (x.gcd u).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have hg := (Nat.gcd_pos_of_pos_right x hu).ne'
    aesop
  rw [hs,← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  by_cases h : x.Coprime u
  · rw [ite_eq_left h,ite_eq_left h.gcd_eq_one]
    norm_num
  · have hh : x.gcd u ≠ 1 := h
    rw [ite_eq_right h,ite_eq_right hh]
    norm_num

/-- Count possible first coordinates. Compatible determinant condition makes
every shared prime of u and S automatically absent from x. -/
theorem first_count (u S c : ℕ) (hu : 0 < u) (hS : 0 < S)
    (avoid : ∀ x d : ℕ, (x:ZMod S)=(c:ZMod S) → d ∣ u → d ∣ x → d.Coprime S)
    (heuler : (∏ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ S), (1-(1:ℝ)/(p:ℝ))) =
      ∑ l ∈ u.divisors.filter (fun l => Nat.Coprime l S),
        ((ArithmeticFunction.moebius l:ℤ):ℝ)/(l:ℝ)) :
    (((range (u*S)).filter (fun x : ℕ => (x:ZMod S)=(c:ZMod S) ∧ x.Coprime u)).card:ℝ) =
      (u:ℝ)*∏ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ S),(1-(1:ℝ)/(p:ℝ)) := by
  classical
  let A := (range (u*S)).filter (fun x : ℕ => (x:ZMod S)=(c:ZMod S))
  let D := u.divisors.filter (fun l => l.Coprime S)
  let mu (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d:ℤ):ℝ)
  have ea : (range (u*S)).filter (fun x : ℕ => (x:ZMod S)=(c:ZMod S) ∧ x.Coprime u) =
      A.filter (fun x => x.Coprime u) := by simp [A,filter_filter]
  rw [ea,heuler]
  have eqs (x : ℕ) (hx : x ∈ A) :
      u.divisors.filter (fun d => d ∣ x) = D.filter (fun d => d ∣ x) := by
    ext d
    simp only [mem_filter,D]
    constructor
    · rintro ⟨hd,hx'⟩
      exact ⟨⟨hd,avoid x d (mem_filter.mp hx).2 (Nat.dvd_of_mem_divisors hd) hx'⟩,hx'⟩
    · rintro ⟨⟨hd,_⟩,hx'⟩
      exact ⟨hd,hx'⟩
  calc
    _ = ∑ x ∈ A, if x.Coprime u then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ = ∑ x ∈ A,∑ d ∈ D, if d ∣ x then mu d else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [coprime_indicator x u hu,eqs x hx,sum_filter]
    _ = ∑ d ∈ D,∑ x ∈ A,if d ∣ x then mu d else 0 := sum_comm
    _ = ∑ d ∈ D, (u:ℝ)*(mu d/(d:ℝ)) := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hd1,hd2⟩ := mem_filter.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hd1
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hu
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      have e : A.filter (fun x => d ∣ x) =
          (range (u*S)).filter (fun x : ℕ => (x:ZMod S)=(c:ZMod S) ∧ d ∣ x) := by simp [A,filter_filter]
      rw [e,exact_residues u S c d hu hS hdvd hd2]
      have he : (↑(u/d):ℝ) = (u:ℝ)/(d:ℝ) := by
        apply (eq_div_iff (by exact_mod_cast hd0.ne')).mpr
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [he]
      ring
    _ = _ := by rw [mul_sum]

end RoughCRTCountAux
namespace RoughCRTCountAux

/-- For a fixed first coordinate coprime to u and a compatible residue
of the second coordinate, the product congruence mod uS has precisely one solution. -/
lemma solve_y (u S x v0 : ℕ) [NeZero S] [NeZero (u*S)] (hu : 0 < u) (hS : 0 < S)
    (hcop : x.Coprime u) (R : ℤ)
    (hcompat : (x:ZMod S)*(v0:ZMod S)=(R:ZMod S)) :
    ∃! y : ZMod (u*S), (y.val:ZMod S)=(v0:ZMod S) ∧ (x:ZMod (u*S))*y=(R:ZMod (u*S)) := by
  letI : NeZero u := ⟨hu.ne'⟩
  have hS0 : (S:ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  have hD : (S:ℤ) ∣ R-(x:ℤ)*(v0:ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ((x:ℤ)*(v0:ℤ)) R S).mp
    push_cast
    exact hcompat
  let δ : ℤ := (R-(x:ℤ)*(v0:ℤ))/(S:ℤ)
  have hδ : (S:ℤ)*δ = R-(x:ℤ)*(v0:ℤ) := by
    simpa [δ,mul_comm] using Int.ediv_mul_cancel hD
  let e := ZMod.unitOfCoprime x hcop
  let k : ZMod u := (↑e⁻¹ : ZMod u)*(δ:ZMod u)
  have hk : (x:ZMod u)*(k.val:ZMod u)=(δ:ZMod u) := by
    rw [ZMod.natCast_zmod_val]
    change (x:ZMod u)*((↑e⁻¹ : ZMod u)*(δ:ZMod u))=(δ:ZMod u)
    rw [← ZMod.coe_unitOfCoprime x hcop,← mul_assoc,Units.mul_inv,one_mul]
  let yn := v0+S*k.val
  let y : ZMod (u*S) := (yn:ZMod (u*S))
  have hyred : (y.val:ZMod S)=(v0:ZMod S) := by
    rw [← castHom_val (Nat.dvd_mul_left S u)]
    change ZMod.castHom (Nat.dvd_mul_left S u) (ZMod S) (yn:ZMod (u*S)) = _
    rw [map_natCast]
    dsimp [yn]
    push_cast
    simp
  have hdiv : (u:ℤ) ∣ δ-(x:ℤ)*(k.val:ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ((x:ℤ)*(k.val:ℤ)) δ u).mp
    push_cast
    exact hk
  have hyprod : (x:ZMod (u*S))*y=(R:ZMod (u*S)) := by
    change (x:ZMod (u*S))*(yn:ZMod (u*S))=_
    have h := mul_dvd_mul_left (S:ℤ) hdiv
    have eq : R-(x:ℤ)*(yn:ℤ) = (S:ℤ)*(δ-(x:ℤ)*(k.val:ℤ)) := by
      dsimp [yn]
      push_cast
      linear_combination -hδ
    have hd : ((u*S:ℕ):ℤ) ∣ R-(x:ℤ)*(yn:ℤ) := by
      rw [eq, Nat.cast_mul,mul_comm]
      exact h
    have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub ((x:ℤ)*(yn:ℤ)) R (u*S)).mpr hd
    push_cast at hcast
    exact hcast
  refine ⟨y,⟨hyred,hyprod⟩,?_⟩
  intro z hz
  have hzred : (z.val:ZMod S)=(y.val:ZMod S) := hz.1.trans hyred.symm
  have hzprod : (x:ZMod (u*S))*z=(x:ZMod (u*S))*y := hz.2.trans hyprod.symm
  have hsd : (S:ℤ) ∣ (y.val:ℤ)-(z.val:ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (z.val:ℤ) (y.val:ℤ) S).mp
    push_cast
    exact hzred
  let w : ℤ := ((y.val:ℤ)-(z.val:ℤ))/(S:ℤ)
  have hw : (S:ℤ)*w=(y.val:ℤ)-(z.val:ℤ) := by simpa [w,mul_comm] using Int.ediv_mul_cancel hsd
  have hNd : ((u*S:ℕ):ℤ) ∣ (x:ℤ)*((y.val:ℤ)-(z.val:ℤ)) := by
    have e := (ZMod.intCast_eq_intCast_iff_dvd_sub ((x:ℤ)*(z.val:ℤ)) ((x:ℤ)*(y.val:ℤ)) (u*S)).mp
      (by push_cast; simpa only [ZMod.natCast_zmod_val] using hzprod)
    convert e using 1 <;> ring
  rw [← hw,Nat.cast_mul,mul_comm (u:ℤ) (S:ℤ),mul_left_comm (x:ℤ) (S:ℤ)] at hNd
  have hud : (u:ℤ) ∣ (x:ℤ)*w := (Int.mul_dvd_mul_iff_left hS0).mp hNd
  have hu0 : (x:ZMod u)*(w:ZMod u)=0 := by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (0:ℤ) ((x:ℤ)*w) u).mpr (by simpa using hud)
    push_cast at h
    exact h.symm
  have hw0 : (w:ZMod u)=0 := (ZMod.isUnit_iff_coprime x u).mpr hcop |>.mul_left_cancel (hu0.trans (mul_zero _).symm)
  have huw : (u:ℤ) ∣ w := by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (0:ℤ) w u).mp (by simpa using hw0.symm)
    simpa using h
  have hNm : ((u*S:ℕ):ℤ) ∣ (y.val:ℤ)-(z.val:ℤ) := by
    rw [← hw,Nat.cast_mul,mul_comm]
    exact mul_dvd_mul_left _ huw
  have hcast := (ZMod.intCast_eq_intCast_iff_dvd_sub (z.val:ℤ) (y.val:ℤ) (u*S)).mpr hNm
  push_cast at hcast
  simpa only [ZMod.natCast_zmod_val] using hcast

end RoughCRTCountAux


namespace RoughCRTCountAux

theorem bound
    (expand : ∀ S u : ℕ, 0 < u →
      (∏ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ S),(1-(1:ℝ)/(p:ℝ))) =
      ∑ l ∈ u.divisors.filter (fun l => Nat.Coprime l S),
        ((ArithmeticFunction.moebius l:ℤ):ℝ)/(l:ℝ))
    (avoid : ∀ (S u u0 c0 v0 d0 x d : ℕ) [NeZero S],
      (u0:ZMod S)*(d0:ZMod S)-(c0:ZMod S)*(v0:ZMod S)=1 →
      (u:ZMod S)=(u0:ZMod S) → (x:ZMod S)=(c0:ZMod S) →
      d ∣ u → d ∣ x → d.Coprime S) :
    ∀ (S u : ℕ) [NeZero S] [NeZero (u * S)] (u0 c0 v0 d0 : ℕ), Squarefree S →
      (u0 : ZMod S)*(d0 : ZMod S)-(c0 : ZMod S)*(v0 : ZMod S)=1 →
      (u:ZMod S)=(u0:ZMod S) →
      (((Finset.univ : Finset (ZMod (u*S) × ZMod (u*S))).filter
        (fun p => (p.1.val:ZMod S)=(c0:ZMod S) ∧ (p.2.val:ZMod S)=(v0:ZMod S) ∧
          p.1*p.2=(u:ZMod (u*S))*(d0:ZMod (u*S))-1)).card:ℝ) =
      (u:ℝ)*∏ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ S),(1-(1:ℝ)/(p:ℝ)) := by
  classical
  intro S u _ _ u0 c0 v0 d0 _ hdet hu0
  have hS : 0 < S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hN : u*S≠0 := NeZero.ne (u*S)
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h => hN (by simp [h]))
  letI : NeZero u := ⟨hu.ne'⟩
  let R : ℤ := (u:ℤ)*(d0:ℤ)-1
  let A := (range (u*S)).filter (fun x : ℕ => (x:ZMod S)=(c0:ZMod S) ∧ x.Coprime u)
  let F := (Finset.univ : Finset (ZMod (u*S) × ZMod (u*S))).filter
        (fun p => (p.1.val:ZMod S)=(c0:ZMod S) ∧ (p.2.val:ZMod S)=(v0:ZMod S) ∧
          p.1*p.2=(u:ZMod (u*S))*(d0:ZMod (u*S))-1)
  have hcompat (x : ℕ) (hx : (x:ZMod S)=(c0:ZMod S)) :
      (x:ZMod S)*(v0:ZMod S)=(R:ZMod S) := by
    dsimp [R]
    push_cast
    rw [hx,hu0]
    linear_combination -hdet
  have good (p : ZMod (u*S) × ZMod (u*S)) (hp : p ∈ F) : p.1.val∈A := by
    have hh := (mem_filter.mp hp).2
    have hx := congrArg (ZMod.castHom (Nat.dvd_mul_right u S) (ZMod u)) hh.2.2
    rw [map_mul,castHom_val,castHom_val,map_sub,map_mul,map_natCast,map_natCast,map_one,
      ZMod.natCast_self,zero_mul,zero_sub] at hx
    have hunit : IsUnit ((p.1.val:ZMod u)*(p.2.val:ZMod u)) := by
      rw [hx]
      exact isUnit_one.neg
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),hh.1,
      (ZMod.isUnit_iff_coprime p.1.val u).mp (isUnit_of_mul_isUnit_left hunit)⟩
  have fibers (x : ℕ) (hx : x ∈ A) :
      ∃! y : ZMod (u*S), (y.val:ZMod S)=(v0:ZMod S) ∧ (x:ZMod (u*S))*y=(R:ZMod (u*S)) := by
    obtain ⟨_,hx1,hx2⟩ := mem_filter.mp hx
    exact solve_y u S x v0 hu hS hx2 R (hcompat x hx1)
  have hF : F.card=A.card := by
    apply card_bij (fun p _ => p.1.val)
    · exact good
    · intro p hp q hq hval
      have h1 : p.1=q.1 := by
        rw [← ZMod.natCast_zmod_val p.1,← ZMod.natCast_zmod_val q.1,hval]
      obtain ⟨y,_,huniq⟩ := fibers p.1.val (good p hp)
      have hh (w : ZMod (u*S) × ZMod (u*S)) (hw : w ∈ F) :
          (w.2.val:ZMod S)=(v0:ZMod S) ∧
            (w.1.val:ZMod (u*S))*w.2=(R:ZMod (u*S)) := by
        obtain ⟨_,_,h2,h3⟩ := mem_filter.mp hw
        refine ⟨h2,?_⟩
        rw [ZMod.natCast_zmod_val]
        dsimp [R]
        push_cast
        exact h3
      have ep := huniq p.2 (hh p hp)
      have eq := huniq q.2 (by simpa only [h1] using hh q hq)
      exact Prod.ext h1 (ep.trans eq.symm)
    · intro x hx
      obtain ⟨y,hy,_⟩ := fibers x hx
      obtain ⟨hlt,hx1,hx2⟩ := mem_filter.mp hx
      have hv : ((x:ZMod (u*S))).val=x := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hlt)]
      refine ⟨((x:ZMod (u*S)),y),mem_filter.mpr ⟨mem_univ _,?_⟩,hv⟩
      refine ⟨?_,hy.1,?_⟩
      · rw [hv]
        exact hx1
      · have hh := hy.2
        dsimp [R] at hh
        push_cast at hh
        exact hh
  change (F.card:ℝ) = _
  rw [hF]
  exact first_count u S c0 hu hS
    (fun x d hx hdu hdx => avoid S u u0 c0 v0 d0 x d hdet hu0 hx hdu hdx) (expand S u hu)

end RoughCRTCountAux
end

theorem Conjectures.Goldbach.RoughKloostermanFourthMomentAndEulerAverage : (by
  classical
  exact
    (∀ (m : ℕ) [NeZero m],
      let K : ZMod m → ZMod m → ℂ := fun h k =>
        ∑ y : (ZMod m)ˣ,
          Complex.exp (2 * Real.pi * Complex.I *
            ((((h * (y : ZMod m) + k * ((y⁻¹ : (ZMod m)ˣ) : ZMod m)).val : ℕ) : ℂ) / (m : ℂ)))
      let τ3 : ℕ := (((Nat.divisors m) ×ˢ (Nat.divisors m)).filter (fun t => t.1 * t.2 ∣ m)).card
      (∀ y1 y2 z1 z2 : (ZMod m)ˣ,
        (y1 : ZMod m) + (y2 : ZMod m) = (z1 : ZMod m) + (z2 : ZMod m) →
        ((y1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((y2⁻¹ : (ZMod m)ˣ) : ZMod m) =
          ((z1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((z2⁻¹ : (ZMod m)ˣ) : ZMod m) →
        ((y1 : ZMod m) + (y2 : ZMod m)) * ((z1 : ZMod m) - (y1 : ZMod m)) *
          ((z1 : ZMod m) - (y2 : ZMod m)) = 0) ∧
      (∀ u v w : ZMod m,
        ((Finset.univ : Finset (ZMod m × ZMod m × ZMod m)).filter
          (fun t => t.1 + t.2.1 = u ∧ t.2.2 - t.1 = v ∧ t.2.2 - t.2.1 = w)).card ≤ 2) ∧
      (∑ h : ZMod m, ∑ k : ZMod m, ‖K h k‖ ^ 4) ≤ 2 * (m : ℝ) ^ 4 * (τ3 : ℝ) ∧
      (∀ (h k : ZMod m) (s : (ZMod m)ˣ),
        K (h * (s : ZMod m)) (k * ((s⁻¹ : (ZMod m)ˣ) : ZMod m)) = K h k) ∧
      (∀ h k : ZMod m,
        let g : ℕ := Nat.gcd (Nat.gcd h.val k.val) m
        ‖K h k‖ ^ 4 * (Nat.totient (m / g) : ℝ) ≤ 2 * (m : ℝ) ^ 4 * (τ3 : ℝ))) ∧
    (∀ (S u : ℕ) [NeZero S] [NeZero (u * S)] (u0 c0 v0 d0 : ℕ),
      Squarefree S →
      (u0 : ZMod S) * (d0 : ZMod S) - (c0 : ZMod S) * (v0 : ZMod S) = 1 →
      (u : ZMod S) = (u0 : ZMod S) →
      (((Finset.univ : Finset (ZMod (u * S) × ZMod (u * S))).filter (fun p =>
          (p.1.val : ZMod S) = (c0 : ZMod S) ∧
          (p.2.val : ZMod S) = (v0 : ZMod S) ∧
          p.1 * p.2 = (u : ZMod (u * S)) * (d0 : ZMod (u * S)) - 1)).card : ℝ) =
        (u : ℝ) * ∏ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ S), (1 - (1 : ℝ) / (p : ℝ))) ∧
    (∀ (S : ℕ) [NeZero S], Squarefree S →
      (((Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod S))).filter (fun M => M.det = 1)).card : ℝ) =
        (S : ℝ) ^ 3 * ∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) ∧
    (∀ S X u0 : ℕ, 1 ≤ S → 1 ≤ X →
      |(∑ u ∈ (Finset.Icc 1 X).filter (fun u => u % S = u0 % S),
          ∏ p ∈ u.primeFactors.filter (fun p => ¬ p ∣ S), (1 - (1 : ℝ) / (p : ℝ))) -
        ((X : ℝ) / (S : ℝ)) *
          (∑ l ∈ (Finset.Icc 1 X).filter (fun l => Nat.Coprime l S),
            ((ArithmeticFunction.moebius l : ℤ) : ℝ) / (l : ℝ) ^ 2)| ≤
        ∑ l ∈ Finset.Icc 1 X, (1 : ℝ) / (l : ℝ))) := by
  classical
  refine ⟨?_, RoughCRTCountAux.bound RoughEulerAverageAux.expansion RoughCRTDetAux.avoid,
    RoughSL2Aux.bound,RoughEulerAverageAux.bound⟩
  intro m inst
  dsimp only
  refine ⟨RoughKloosAux.algebra,RoughKloosAux.fiber,?_,?_,?_⟩
  · simpa only [RoughKloosAux.K_exp, RoughKloosAux.divPairs] using (RoughKloosAux.fourth (m:=m))
  · intro h k s
    simpa only [RoughKloosAux.K_exp] using RoughKloosAux.scaling h k s
  · intro h k
    simpa only [RoughKloosAux.K_exp, RoughKloosAux.divPairs] using RoughKloosAux.orbit h k
