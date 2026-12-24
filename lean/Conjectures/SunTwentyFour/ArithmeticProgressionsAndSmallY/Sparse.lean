import Mathlib
import Conjectures.SunTwentyFour.ArithmeticProgressionsAndSmallY.Sieves
import Conjectures.SunTwentyFour.ArithmeticProgressionsAndSmallY.Progressions

section
namespace SmallY.Poly
open Finset
open scoped Classical

section Vand
variable {R : Type} [CommRing R]
variable (D : ℕ)
def head (x : R) := x^4 + (2*D*x+24*(D:R)^2)^2
def g1 (x y : R) := (x+y)*(x^2+y^2+4*(D:R)^2)+96*(D:R)^3
def g2 (x y z : R) := x^2+y^2+z^2+x*y+x*z+y*z+4*(D:R)^2
def g3 (x y z w : R) := x+y+z+w

lemma step1 {x y : R} (h : head D x=head D y) : (y-x)*g1 D x y=0 := by
  unfold g1
  unfold head at h
  linear_combination -h

lemma step2 {x y z : R} (h : head D x=head D y) (h' : head D x=head D z) :
    (y-x)*(z-x)*(z-y)*g2 D x y z=0 := by
  have e : (z-y)*g2 D x y z = g1 D x z-g1 D x y := by unfold g1 g2;ring
  rw [mul_assoc _ (z-y),e]
  linear_combination (y-x)*step1 D h' - (z-x)*step1 D h

lemma step3 {x y z w : R} (h : head D x=head D y) (h' : head D x=head D z) (h'' : head D x=head D w) :
    (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*g3 x y z w=0 := by
  have e : (w-z)*g3 x y z w = g2 D x y w-g2 D x y z := by unfold g2 g3;ring
  rw [mul_assoc _ (w-z),e]
  linear_combination (z-x)*(z-y)*step2 D h h'' - (w-x)*(w-y)*step2 D h h'

lemma step4 {x y z w u : R} (h : head D x=head D y) (h' : head D x=head D z)
    (h'' : head D x=head D w) (h''' : head D x=head D u) :
    (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*(u-x)*(u-y)*(u-z)*(u-w)=0 := by
  have e : u-w = g3 x y z u-g3 x y z w := by unfold g3;ring
  rw [e]
  generalize hx : y-x = a
  generalize hy : z-x = b
  generalize hz : z-y = c
  generalize hw : w-x = d
  generalize hv : w-y = i
  generalize hu : w-z = j
  generalize hr : u-x = l
  generalize hs : u-y = m
  generalize ht : u-z = n
  have ha := step3 D h h' h''
  have hb := step3 D h h' h'''
  rw [hx,hy,hz,hw,hv,hu] at ha
  rw [hx,hy,hz,hr,hs,ht] at hb
  linear_combination d*i*j*hb - l*m*n*ha
end Vand

variable (D : ℕ)
lemma separate {q B x y z w u : ℕ}
    (h1 : x<y) (h2 : y<z) (h3 : z<w) (h4 : w<u) (h5 : u<x+B)
    (h : head D (x:ZMod q)=head D (y:ZMod q)) (h' : head D (x:ZMod q)=head D (z:ZMod q))
    (h'' : head D (x:ZMod q)=head D (w:ZMod q)) (h''' : head D (x:ZMod q)=head D (u:ZMod q)) : q ≤ B^10 := by
  let d := (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*(u-x)*(u-y)*(u-z)*(u-w)
  have hd : q ∣ d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold d
    push_cast [Nat.cast_sub (show x≤y by omega),Nat.cast_sub (show x≤z by omega),
      Nat.cast_sub (show y≤z by omega),Nat.cast_sub (show x≤w by omega),
      Nat.cast_sub (show y≤w by omega),Nat.cast_sub (show z≤w by omega),
      Nat.cast_sub (show x≤u by omega),Nat.cast_sub (show y≤u by omega),
      Nat.cast_sub (show z≤u by omega),Nat.cast_sub (show w≤u by omega)]
    exact step4 D h h' h'' h'''
  have hd' : 0<d := by unfold d;repeat' first | apply Nat.mul_pos | omega
  apply (Nat.le_of_dvd hd' hd).trans
  unfold d
  rw [show B^10=B*B*B*B*B*B*B*B*B*B by ring]
  gcongr <;> omega
end SmallY.Poly
namespace SmallY.Poly
open Finset
open scoped Classical

variable (D : ℕ)
noncomputable def hits (P q : ℕ) (t : ZMod q) := (range P).filter fun x : ℕ => head D (x:ZMod q)=t

lemma packed {P q B : ℕ} (t : ZMod q) (hB : 0<B) (hb : B^10<q) (k : ℕ) :
    ((hits D P q t).filter fun x => x/B=k).card ≤ 4 := by
  let s := (hits D P q t).filter fun x => x/B=k
  by_contra! h
  have h5 : 5 ≤ s.card := h
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq h5
  let f := u.orderEmbOfFin hc
  have hm (i : Fin 5) : f i / B=k ∧ head D (f i:ZMod q)=t := by
    obtain ⟨hi,he⟩ := mem_filter.mp (hu (u.orderEmbOfFin_mem hc i))
    exact ⟨he,(mem_filter.mp hi).2⟩
  have hl : f 4 < f 0+B := by
    have he := Nat.lt_div_mul_add (a:=f 4) hB
    have hh := Nat.div_mul_le_self (f 0) B
    rw [(hm 4).1] at he
    rw [(hm 0).1] at hh
    omega
  apply (not_le_of_gt hb)
  exact separate D (f.strictMono (by decide : (0:Fin 5)<1))
    (f.strictMono (by decide : (1:Fin 5)<2)) (f.strictMono (by decide : (2:Fin 5)<3))
    (f.strictMono (by decide : (3:Fin 5)<4)) hl
    ((hm 0).2.trans (hm 1).2.symm) ((hm 0).2.trans (hm 2).2.symm)
    ((hm 0).2.trans (hm 3).2.symm) ((hm 0).2.trans (hm 4).2.symm)

lemma packed_total {P q B : ℕ} (t : ZMod q) (hB : 0<B) (hb : B^10<q) (hle : B≤P) :
    (hits D P q t).card*B ≤ 8*P := by
  have hm : Set.MapsTo (fun x => x/B) ↑(hits D P q t) ↑(range (P/B+1)) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hx).1).le))
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (fun k _ => packed D (P:=P) t hB hb k)))
  rw [sum_const,smul_eq_mul,card_range]
  nlinarith [Nat.div_mul_le_self P B]

lemma hits_bound {P q : ℕ} (hq : 0<q) (hle : q ≤ P^10) (t : ZMod q) :
    ((hits D P q t).card:ℝ)*(q:ℝ)^((1:ℝ)/10) ≤ 16*P := by
  by_cases h1 : q=1
  · subst q
    have hc : (hits D P 1 t).card ≤ P := (card_filter_le _ _).trans (card_range _).le
    simp only [Nat.cast_one,Real.one_rpow,mul_one]
    exact_mod_cast (show (hits D P 1 t).card ≤ 16*P by omega)
  have hex : ∃ r : ℕ, q ≤ r^10 := ⟨P,hle⟩
  obtain ⟨B,hB⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    norm_num at this
    omega)
  have hub := Nat.find_spec hex
  rw [hB] at hub
  have hpos : 0<B := by
    by_contra! hh
    have : B=0 := by omega
    rw [this] at hub
    norm_num at hub
    omega
  have hlt : B^10<q := lt_of_not_ge (Nat.find_min hex (show B < Nat.find hex by omega))
  have hle' := (Nat.pow_lt_pow_iff_left (by decide : 10 ≠ 0)).mp (hlt.trans_le hle)
  have hr : (q:ℝ)^((1:ℝ)/10) ≤ (B+1:ℝ) := by
    have hcast : (q:ℝ) ≤ (B+1:ℝ)^10 := by exact_mod_cast hub
    apply le_trans (Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0:ℝ) ≤ 1/10))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hh : ((hits D P q t).card:ℝ)*B ≤ 8*P := by exact_mod_cast packed_total D t hpos hlt hle'.le
  have hpos' : (1:ℝ) ≤ B := by exact_mod_cast hpos
  nlinarith [Nat.cast_nonneg (α:=ℝ) (hits D P q t).card]
end SmallY.Poly
end

section
namespace SmallY.Poly
open Finset IwaniecShift.Selberg.CentralSelberg Tail24
open scoped Classical
noncomputable section

def w (p : ℕ) : ℝ := 15 / (p:ℝ)
def w' (p : ℕ) : ℝ := 15 * ((p:ℝ)^((11:ℝ)/10))⁻¹
def M : ℝ := 16 * Real.exp (15 * zetaC (11/10))

lemma M_pos : 0<M := by unfold M;positivity

lemma point {n X : ℕ} (hn : n≤X) (hx : 0<X) :
    (singular n)^2 ≤ ∑ t ∈ X.primesLE.powerset,
      if index t ∣ n ∧ index t≤X then ∏ p ∈ t,w p else 0 := by
  let F := n.primeFactors.filter (fun p => 2<p)
  have hsub : F ⊆ X.primesLE := by
    intro p hp
    obtain ⟨hq,_⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2)
      (Nat.dvd_of_mem_primeFactors hq)).trans hn,Nat.prime_of_mem_primeFactors hq⟩
  have hlocal (p : ℕ) (hp : p ∈ F) :
      (1+1/((p:ℝ)-2))^2 ≤ 1+w p := by
    have h : (3:ℝ)≤p := by exact_mod_cast (mem_filter.mp hp).2
    have h1 : (0:ℝ)<p-2 := by linarith
    have h0 : (0:ℝ)<p := by linarith
    unfold w
    field_simp
    nlinarith
  have h1 : (singular n)^2 ≤ ∏ p ∈ F, (1+w p) := by
    rw [singular,←prod_pow]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) hlocal
  rw [prod_one_add] at h1
  apply h1.trans
  have he : (∑ t ∈ F.powerset, ∏ p ∈ t,w p) =
      ∑ t ∈ F.powerset, if index t ∣ n ∧ index t≤X then ∏ p ∈ t,w p else 0 := by
    apply sum_congr rfl
    intro t ht
    have hs : t ⊆ n.primeFactors := (mem_powerset.mp ht).trans (filter_subset _ _)
    have hd : index t ∣ n := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs).trans
      (Nat.prod_primeFactors_dvd n)
    have hl : index t≤X := by
      by_cases h : n=0
      · have ht0 : t=∅ := by simpa [h] using hs
        simpa [ht0,index] using (show 1≤X by omega)
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd).trans hn
    rw [ite_eq_left ⟨hd,hl⟩]
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hsub)
  intro t _ _
  split
  · apply prod_nonneg;intro p _;unfold w;positivity
  · exact le_rfl

lemma local_factor {p : ℕ} (hp : 0<p) :
    w' p * (p:ℝ)^((1:ℝ)/10) = w p := by
  unfold w w'
  rw [show (11:ℝ)/10=1+1/10 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  field_simp

lemma global_bound (X : ℕ) :
    (∑ t ∈ X.primesLE.powerset, ∏ p ∈ t, w' p) ≤ Real.exp (15 * zetaC (11/10)) := by
  rw [←prod_one_add]
  calc
    _ ≤ ∏ p ∈ X.primesLE, Real.exp (w' p) := by
      apply prod_le_prod₀
      · intro p _; unfold w';positivity
      · intro p _; linarith only [Real.add_one_le_exp (w' p)]
    _ ≤ _ := by
      rw [←Real.exp_sum,Real.exp_le_exp]
      unfold w'
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (zeta_sum (by norm_num) _) (by norm_num)
end
end SmallY.Poly
end

section
namespace SmallY.Poly
open Finset IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

lemma weighted_mean {ι : Type} (s : Finset ι) (x f : ι → ℕ) (D P : ℕ)
    (goal : ℕ → ℕ) (hp : 0<P) (hx : ∀ i ∈ s, x i<P)
    (hinj : Set.InjOn x ↑s) (hf : ∀ i ∈ s, f i ≤ P^10)
    (he : ∀ i ∈ s, ∀ q : ℕ, q ∣ f i → head D (x i:ZMod q)=(goal q:ZMod q)) :
    ∑ i ∈ s, (singular (f i))^2 ≤ M*P := by
  let S := (P^10).primesLE
  have aux (t : Finset ℕ) (ht : t ∈ S.powerset) :
      (∑ i ∈ s, if index t ∣ f i ∧ index t≤P^10 then ∏ p ∈ t,w p else 0)
        ≤ 16*(P:ℝ)*(∏ p ∈ t,w' p) := by
    let q := index t
    have hpr (p : ℕ) (h : p ∈ t) : 0<p :=
      (Nat.prime_of_mem_primesLE (mem_powerset.mp ht h)).pos
    have hq : 0<q := prod_pos hpr
    have hn : 0≤∏ p ∈ t,w' p := prod_nonneg fun p _ => by unfold w';positivity
    by_cases hh : q≤P^10
    · have hb : (s.filter fun i => q ∣ f i).card ≤ (hits D P q (goal q)).card := by
        apply card_le_card_of_injOn x
        · intro i hi
          obtain ⟨hi,hf⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨mem_range.mpr (hx i hi),he i hi q hf⟩
        · intro i hi j hj e
          exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1 e
      have hw : (∏ p ∈ t,w p) = (∏ p ∈ t,w' p)*(q:ℝ)^((1:ℝ)/10) := by
        unfold q index
        rw [Nat.cast_prod,←Real.finsetProd_rpow t (fun p => (p:ℝ)) (fun p _ => by positivity),←prod_mul_distrib]
        exact prod_congr rfl (fun p h => (local_factor (hpr p h)).symm)
      change (∑ i ∈ s, if q ∣ f i ∧ q≤P^10 then ∏ p ∈ t,w p else 0) ≤ _
      simp only [hh,and_true,←sum_filter,sum_const,nsmul_eq_mul,hw]
      rw [mul_left_comm,mul_comm _ (∏ p ∈ t,w' p)]
      apply mul_le_mul_of_nonneg_left _ hn
      apply le_trans _ (hits_bound D hq hh (goal q))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    · have e : ¬index t≤P^10 := hh
      simp only [e,and_false,ite_false,sum_const_zero]
      positivity
  apply (sum_le_sum (fun i hi => point (hf i hi) (by positivity))).trans
  rw [sum_comm]
  apply (sum_le_sum aux).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (global_bound (P^10)) (by positivity : (0:ℝ)≤16*P)).trans
  unfold M
  exact le_of_eq (by ring)
end
end SmallY.Poly
end

section
namespace SmallY.Poly
open Finset IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def form (D a b : ℕ) := ∃ y : ℕ, D*(2*a+D)=24*y ∧ b=a^4+y^2

lemma value_mod {D a b : ℕ} (h : form D a b) (q : ℕ) :
    head D (↑(24*a:ℕ) : ZMod q) = ↑(576^2*b:ℕ) := by
  obtain ⟨y,he,rfl⟩ := h
  have hm := congrArg (fun i : ℕ => (i:ZMod q)) he
  unfold head
  push_cast at hm ⊢
  have e : (2:ZMod q)*D*(24*a)+24*(D:ZMod q)^2 = 576*y := by linear_combination 24*hm
  rw [e]
  ring

lemma mean_form {ι : Type} {s : Finset ι} {a b : ι → ℕ} {D P : ℕ}
    (hp : 0<P) (hx : ∀ i ∈ s, 24*a i<P) (hi : Set.InjOn a ↑s)
    (hb : ∀ i ∈ s, b i≤P^10) (he : ∀ i ∈ s, form D (a i) (b i)) :
    ∑ i ∈ s, (singular (b i))^2 ≤ M*P := by
  refine weighted_mean s (fun i => 24*a i) b D P (fun _ => 0) hp hx ?_ hb ?_
  · intro i h j g e
    exact hi h g (Nat.eq_of_mul_eq_mul_left (by decide : 0<24) e)
  · intro i h q hq
    rw [value_mod (he i h),Nat.cast_zero]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right hq _)

lemma mean_diff {ι : Type} {s : Finset ι} {a b : ι → ℕ} {D P : ℕ}
    (hp : 0<P) (hx : ∀ i ∈ s, 24*a i<P) (hi : Set.InjOn a ↑s)
    (hb : ∀ i ∈ s, b i≤P^10) (he : ∀ i ∈ s, form D (a i) (b i))
    (r : ℕ) (hr : r≤P^10) :
    ∑ i ∈ s, (singular (Nat.dist (b i) r))^2 ≤ M*P := by
  refine weighted_mean s (fun i => 24*a i) (fun i => Nat.dist (b i) r) D P
    (fun _ => 576^2*r) hp hx ?_ ?_ ?_
  · intro i h j g e
    exact hi h g (Nat.eq_of_mul_eq_mul_left (by decide : 0<24) e)
  · intro i h
    have := hb i h
    unfold Nat.dist
    omega
  · intro i h q hq
    have hc : b i ≡ r [MOD q] := by
      rcases le_total (b i) r with hl|hl
      · rw [Nat.dist_eq_sub_of_le hl] at hq
        exact (Nat.modEq_iff_dvd' hl).mpr hq
      · rw [Nat.dist_eq_sub_of_le_right hl] at hq
        exact ((Nat.modEq_iff_dvd' hl).mpr hq).symm
    rw [value_mod (he i h)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc.mul_left _)

lemma mean_linear {ι : Type} {s : Finset ι} {a : ι → ℕ} {P : ℕ}
    (hp : 0<P) (hx : ∀ i ∈ s, a i<P) (hi : Set.InjOn a ↑s) :
    ∑ i ∈ s, (singular (a i))^2 ≤ M*P := by
  apply weighted_mean s a a 0 P (fun _ => 0) hp hx hi
  · intro i h
    exact (hx i h).le.trans (Nat.le_self_pow (by decide) _)
  · intro i _ q hq
    simp [head,(ZMod.natCast_eq_zero_iff _ _).mpr hq]

end
end SmallY.Poly
end

section
namespace SmallY.U
open Finset SmallY.Poly Upper IwaniecShift.Selberg.CentralSelberg
open scoped Classical
noncomputable section

def offset (d a : ℕ) := a^4+(d*(2*a+d)/24)^2
def row (X d : ℕ) := (range (X/d+1)).filter fun a =>
  d ≤ X/d ∧ 24 ∣ d*(2*a+d)
def targets (X N : ℕ) := (Icc 1 X).biUnion fun d =>
    (row X d).biUnion fun a => pairs (offset d a) (offset d a) N

lemma row_mean (X d : ℕ) :
    ∑ a ∈ row X d, (singular (offset d a))^2 ≤ M*(24*((X/d:ℕ)+1:ℝ)) := by
  let V := X/d+1
  have hv : 0<V := Nat.succ_pos _
  have hp : 0<24*V := by positivity
  have hu (a : ℕ) (ha : a ∈ row X d) : a<V ∧ d<V :=
    ⟨mem_range.mp (mem_filter.mp ha).1,Nat.lt_succ_of_le (mem_filter.mp ha).2.1⟩
  have he (a : ℕ) (ha : a ∈ row X d) : form d a (offset d a) := by
    refine ⟨d*(2*a+d)/24,?_,rfl⟩
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2.2).symm
  have hl (a : ℕ) (ha : a ∈ row X d) : offset d a ≤ (24*V)^10 := by
    obtain ⟨h1,h2⟩ := hu a ha
    have hh : d*(2*a+d)/24 ≤ V^2 := by
      apply Nat.div_le_of_le_mul
      nlinarith
    have hh' := Nat.pow_le_pow_left hh 2
    apply le_trans _ (Nat.pow_le_pow_right hp (by decide : 4≤10))
    unfold offset
    nlinarith [Nat.pow_le_pow_left h1.le 4]
  have hb := mean_form hp (fun a ha => Nat.mul_lt_mul_of_pos_left (hu a ha).1 (by decide : 0<24))
    (fun _ _ _ _ e => e) hl he
  simpa [V] using hb

lemma zero_y {p x z w : ℕ} (h : p % 8 = 7) (he : p=x^2+z^2+w^2) : False := by
  have h8 : (p:ZMod 8)=7 := (ZMod.natCast_eq_natCast_iff p 7 8).mpr (show p ≡ 7 [MOD 8] from h)
  rw [he] at h8
  push_cast at h8
  have hno : ∀ a b c : ZMod 8, a^2+b^2+c^2 ≠ 7 := by decide
  exact hno _ _ _ h8

lemma cover {N X p x y z w : ℕ} (hp : p ∈ Icc 7 N) (hprime : p.Prime)
    (h7 : p % 8 = 7) (e : p=x^2+y^2+z^2+w^2) (hx : IsSquare x)
    (hy : IsSquare (x+24*y)) (hxy : 24*y≤X) : p ∈ targets X N := by
  have hy0 : 0<y := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    exact zero_y (x:=x) (z:=z) (w:=w) h7 (by simpa [this] using e)
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have hab : a<b := by nlinarith
  let d := b-a
  have hd : 0<d := by unfold d;omega
  have hba : b=a+d := by dsimp [d];omega
  rw [hba] at hb
  have h : d*(2*a+d)=24*y := by nlinarith
  have hv : 2*a+d ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm,h];exact hxy)
  have hd' : d≤X := (show d≤X/d by omega).trans (Nat.div_le_self _ _)
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,hd'⟩,mem_biUnion.mpr ⟨a,?_,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,⟨y,h⟩⟩
  have he : binary (offset d a) p := by
    refine ⟨z,w,?_⟩
    rw [offset,h,Nat.mul_div_cancel_left y (by decide : 0<24),e]
    ring
  have hp' := mem_Icc.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hp'.2⟩,hprime⟩,he,he⟩
end
end SmallY.U
end

section
namespace SmallY.U
open Finset SmallY.Poly Upper IwaniecShift.Selberg.CentralSelberg Filter
open scoped Classical
noncomputable section

lemma harm_up (X : ℕ) :
    (∑ d ∈ Icc 1 X, (((X/d:ℕ):ℝ)+1)) ≤ (X:ℝ)*(2+Real.log X) := by
  have hu (d : ℕ) (hd : d ∈ Icc 1 X) : ((X/d:ℕ):ℝ) ≤ (X:ℝ)*(d:ℝ)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (mem_Icc.mp hd).1 : (0:ℝ)<d)]
    exact_mod_cast Nat.div_mul_le_self X d
  have he := sum_le_sum hu
  rw [←mul_sum] at he
  have h : (∑ d ∈ Icc 1 X, (d:ℝ)⁻¹) ≤ 1+Real.log X := by
    have hh := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    exact hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  have hh : (Icc 1 X).card=X := by simp
  rw [hh]
  linarith only [he,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) X)]

lemma union_cost {ι : Type} (s : Finset ι) (sets : ι → Finset ℕ) (F : ι → ℝ)
    {w : ℝ} (hw : 0≤w) (h : ∀ i ∈ s, ((sets i).card:ℝ)*w ≤ F i) :
    ((s.biUnion sets).card:ℝ)*w ≤ ∑ i ∈ s,F i := by
  have hc : ((s.biUnion sets).card:ℝ) ≤ ∑ i ∈ s, ((sets i).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  apply (mul_le_mul_of_nonneg_right hc hw).trans
  rw [sum_mul]
  exact sum_le_sum h

lemma targets_estimate (h : upperGoal) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
      ((targets X N).card:ℝ)*Real.log N*Real.sqrt (Real.log N) ≤ C * N * X * (2+Real.log X) := by
  obtain ⟨A,hA,H⟩ := h
  have hM := M_pos
  refine ⟨A*M*24,by positivity,?_⟩
  filter_upwards [H] with N hn
  intro X
  have hl := Real.log_natCast_nonneg N
  let W := Real.log N*Real.sqrt (Real.log N)
  have hw : 0≤W := by unfold W;positivity
  have row0 (d : ℕ) (_hd : d ∈ Icc 1 X) :
      (((row X d).biUnion fun a => pairs (offset d a) (offset d a) N).card:ℝ)*W ≤
        A*N*M*24*(((X/d:ℕ):ℝ)+1) := by
    have h1 (a : ℕ) (ha : a ∈ row X d) :
        ((pairs (offset d a) (offset d a) N).card:ℝ)*W ≤ A*N*(singular (offset d a))^2 := by
      have hpos : 0<offset d a := by
        obtain ⟨h1,_,h2⟩ := mem_filter.mp ha
        have hd := (mem_Icc.mp _hd).1
        have h3 : 0<d*(2*a+d) := by positivity
        have h4 : 0<d*(2*a+d)/24 := Nat.div_pos (Nat.le_of_dvd h3 h2) (by decide)
        unfold offset
        positivity
      have hu := hn _ _ _ (for_one hpos)
      simp only [deg,ite_true,pow_one] at hu
      unfold W
      linarith only [hu]
    apply (union_cost (row X d) (fun a => pairs (offset d a) (offset d a) N) _ hw h1).trans
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (row_mean X d) (by positivity : 0≤A*N)).trans_eq (by ring)
  rw [mul_assoc]
  apply (union_cost (Icc 1 X) (fun d =>
    (row X d).biUnion fun a => pairs (offset d a) (offset d a) N) _ hw row0).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (harm_up X) (by positivity : 0≤A*N*M*24)).trans_eq (by ring)
end
end SmallY.U
end

section
namespace SmallY
open Real Filter
open scoped Classical
noncomputable section

def goodScale (N T : ℕ) := 3 ≤ T ∧ 1≤ Real.log T ∧
    (T:ℝ)^4*Real.log T ≤ Real.sqrt (Real.log N) ∧
    Real.sqrt (Real.log N) ≤ 32*(T:ℝ)^4*Real.log T

lemma find_scale (D : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, D≤T ∧ goodScale N T := by
  let m := max D 3
  have hL := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hL.eventually_ge_atTop ((m:ℝ)^4*Real.log m)] with N hn
  change (m:ℝ)^4*Real.log m ≤ Real.sqrt (Real.log N) at hn
  have hx : ∃ k : ℕ, 3≤k ∧ Real.sqrt (Real.log N)<(k:ℝ)^4*Real.log k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (max 3 (Real.sqrt (Real.log N)))
    have h3 : (3:ℝ)<k := (le_max_left _ _).trans_lt hk
    have hl : 1 ≤ Real.log k := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        (show Real.exp 1 ≤ (k:ℝ) by linarith [Real.exp_one_lt_d9])
    refine ⟨k,by exact_mod_cast h3.le,?_⟩
    apply ((le_max_right _ _).trans_lt hk).trans_le
    exact (le_self_pow₀ (by linarith) (by decide : 4≠0)).trans
      (le_mul_of_one_le_right (by positivity) hl)
  let k := Nat.find hx
  obtain ⟨hk,hk'⟩ := Nat.find_spec hx
  change 3≤k at hk
  change Real.sqrt (Real.log N)<(k:ℝ)^4*Real.log k at hk'
  have hmk : m<k := by
    by_contra! h
    have hv : (k:ℝ)^4*Real.log k ≤ (m:ℝ)^4*Real.log m := by
      have h1 := Real.log_natCast_nonneg k
      have h0 : (0:ℝ)<k := by positivity
      gcongr
    exact hk'.not_ge (hv.trans hn)
  let T := k-1
  have hm : m≤T := by dsimp [T];omega
  have ht : 3≤T := (le_max_right _ _).trans hm
  have ht3 : (3:ℝ)≤T := by exact_mod_cast ht
  have hl : 1 ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (T:ℝ) by linarith [Real.exp_one_lt_d9])
  refine ⟨T,(le_max_left _ _).trans hm,ht,hl,le_of_not_gt (fun h =>
    Nat.find_min hx (show T<k by dsimp [T];omega) ⟨ht,h⟩),?_⟩
  have he : (k:ℝ)=T+1 := by exact_mod_cast (show k=T+1 by dsimp [T];omega)
  have hlog : Real.log k ≤ 2*Real.log T := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<k) (by nlinarith : (k:ℝ)≤(T:ℝ)^2)
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  apply hk'.le.trans
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : (k:ℝ)≤2*T) 4)
    hlog (Real.log_natCast_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)
end
end SmallY
end

section
namespace SmallY
open Real Filter
noncomputable section

lemma log_range {N T p : ℕ} (hs : goodScale N T) (hp : p≤N) (hg : N<p^2) :
    Real.log T ≤ Real.log (Real.log p) ∧ Real.log (Real.log p) ≤ 20*Real.log T ∧
      Real.sqrt (Real.log N) ≤ 2*Real.sqrt (Real.log p) ∧
      Real.sqrt (Real.log p) ≤ Real.sqrt (Real.log N) := by
  obtain ⟨ht,hl,hs,hu⟩ := hs
  have ht3 : (3:ℝ)≤T := by exact_mod_cast ht
  have hn0 : 0<N := by
    by_contra! h
    have : p=0 := by omega
    subst p
    norm_num at hg
  have hp0 : 0<p := by
    by_contra! h
    have : p=0 := by omega
    subst p
    norm_num at hg
  have he := Real.log_le_log (by positivity : (0:ℝ)<N)
    (by exact_mod_cast hg.le : (N:ℝ)≤(p:ℝ)^2)
  rw [Real.log_pow] at he
  norm_num at he
  have hxp := Real.log_le_log (by positivity : (0:ℝ)<p) (by exact_mod_cast hp : (p:ℝ)≤N)
  have hL := Real.log_natCast_nonneg N
  have hx : (T:ℝ)^4 ≤ Real.sqrt (Real.log N) :=
    (le_mul_of_one_le_right (by positivity) hl).trans hs
  have hh := pow_le_pow_left₀ (by positivity) hx 2
  rw [Real.sq_sqrt hL,←pow_mul] at hh
  have hlp : (T:ℝ) ≤ Real.log p := by
    have h2 : (T:ℝ)^2 ≤ (T:ℝ)^(4*2) :=
      pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  have hlp0 : 0 < Real.log p := by linarith
  refine ⟨Real.log_le_log (by positivity) hlp,?_,?_,Real.sqrt_le_sqrt hxp⟩
  · have ht' : Real.log T ≤ (T:ℝ) := (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<T)).trans
      (by linarith)
    have hpow : (32:ℝ) ≤ (T:ℝ)^5 := by
      apply (show (32:ℝ) ≤ 3^5 by norm_num).trans
      gcongr
    have hh' : Real.sqrt (Real.log N) ≤ (T:ℝ)^10 := by
      apply hu.trans
      apply (mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity : 0≤(T:ℝ)^4))
        ht' (by linarith) (by positivity)).trans
      exact le_of_eq (by ring)
    have hmax := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh' 2
    rw [Real.sq_sqrt hL,←pow_mul] at hmax
    have e := Real.log_le_log hlp0 (hxp.trans hmax)
    rw [Real.log_pow] at e
    norm_num at e
    exact e
  · apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt hlp0.le]
    exact ⟨by positivity,by linarith⟩

lemma tiny_primes {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Real.sqrt N*Real.log N ≤ ε*N := by
  have hs := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/2)).bound hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hs] with N hn
  change ‖Real.log N^(1:ℝ)‖ ≤ ε*‖(N:ℝ)^((1:ℝ)/2)‖ at hn
  rw [Real.rpow_one,←Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  apply (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans
  rw [mul_left_comm,Real.mul_self_sqrt (by positivity)]

end
end SmallY
end

section
namespace SmallY.U
open Finset Upper Filter
open scoped Classical
noncomputable section

lemma threshold_small {N T p y : ℕ} {δ : ℝ} (hδ : 0<δ) (hs : goodScale N T)
    (hp : p≤N) (hg : N<p^2)
    (hy : (y:ℝ)*Real.log (Real.log p) ≤ (δ/768)*Real.sqrt (Real.log p)) :
    24*y≤⌊δ*(T:ℝ)^4⌋₊ := by
  obtain ⟨h1,_,_,h2⟩ := log_range hs hp hg
  have hh := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) y)).trans
    (hy.trans (mul_le_mul_of_nonneg_left (h2.trans hs.2.2.2) (by positivity)))
  apply (Nat.le_floor_iff (by positivity)).mpr
  push_cast
  have hl := hs.2.1
  apply le_of_mul_le_mul_right _ (show 0<Real.log T by linarith)
  linarith only [hh]

lemma upper_final (h : upperGoal) : (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      (((Finset.Icc 7 X).filter (fun p => p.Prime ∧ p % 8 = 7 ∧
        ∃ x y z w : ℕ, p = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧
          IsSquare x ∧ IsSquare (x + 24 * y) ∧
          (y : ℝ) * Real.log (Real.log (p : ℝ)) ≤ η * Real.sqrt (Real.log (p : ℝ)))).card : ℝ) ≤
        ε * ((X : ℝ) / Real.log (X : ℝ))) := by
  intro ε hε
  obtain ⟨C,hC,H⟩ := targets_estimate h
  let δ := min 1 (ε/(12*C))
  have hδ : 0<δ := lt_min zero_lt_one (by positivity)
  have he : δ*(12*C) ≤ ε := (le_div_iff₀ (by positivity : 0<12*C)).mp (min_le_right ..)
  have hs := ((H.and (find_scale 3)).and (tiny_primes (by positivity : 0<ε/2)))
  obtain ⟨X0,hX⟩ := eventually_atTop.mp hs
  refine ⟨δ/768,by positivity,max X0 16,le_max_right _ _,?_⟩
  intro N hn
  obtain ⟨⟨hN,⟨T,ht,hs⟩⟩,hsmall⟩ := hX N ((le_max_left _ _).trans hn)
  let X := ⌊δ*(T:ℝ)^4⌋₊
  have hxt : (X:ℝ) ≤ δ*(T:ℝ)^4 := Nat.floor_le (by positivity)
  have hl := hs.2.1
  have hlog : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hsqrt := Real.sqrt_pos.mpr hlog
  have hxlog : Real.log X ≤ 4*Real.log T := by
    by_cases h0 : X=0
    · rw [h0,Nat.cast_zero,Real.log_zero];linarith
    have hxt' : (X:ℝ)≤(T:ℝ)^4 := hxt.trans (mul_le_of_le_one_left (by positivity) (min_le_left ..))
    have hx := Real.log_le_log (by positivity : (0:ℝ)<X) hxt'
    rw [Real.log_pow] at hx
    simpa using hx
  have hc : ((targets X N).card:ℝ)*Real.log N ≤ ε/2*N := by
    apply le_of_mul_le_mul_right _ hsqrt
    apply (hN X).trans
    have hc1 : 2+Real.log X ≤ 6*Real.log T := by linarith
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hxt (by positivity : 0≤C*N)) hc1
      (by linarith [Real.log_natCast_nonneg X]) (by positivity)).trans
    have hh := mul_le_mul_of_nonneg_right he
      (by positivity : 0≤(N:ℝ)*((T:ℝ)^4*Real.log T))
    have hv := mul_le_mul_of_nonneg_left hs.2.2.1 (by positivity : 0≤ε*N)
    linarith only [hh,hv]
  have hcard : ((Icc 1 (Nat.sqrt N) ∪ targets X N).card:ℝ) ≤ Real.sqrt N+(targets X N).card := by
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add]
    apply add_le_add _ le_rfl
    rw [show (Icc 1 (Nat.sqrt N)).card=Nat.sqrt N by simp]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' N)
  apply le_trans _ (hcard.trans ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hi,hp,h7,x,y,z,w,eq,_,hx,hy,hyl⟩ := mem_filter.mp hp
    by_cases hg : N<p^2
    · exact mem_union_right _ (cover hi hp h7 eq hx hy (threshold_small hδ hs (mem_Icc.mp hi).2 hg hyl))
    · exact mem_union_left _ (mem_Icc.mpr ⟨by have := mem_Icc.mp hi;omega,
        Nat.le_sqrt.mpr (by simpa [sq] using le_of_not_gt hg)⟩)
  · rw [← mul_div_assoc,le_div_iff₀ hlog]
    linarith only [hc,hsmall]
end
end SmallY.U
end
