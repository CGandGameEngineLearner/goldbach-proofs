import Conjectures.GaussianBeal.NineteenFour.B

namespace G19
open NumberField
open NumberField.Units


namespace Cb
open NumberField Module
open scoped nonZeroDivisors

variable {e f : G} {K : Type} [Field K] [NumberField K]
lemma smallClass (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (hn : e*f ≠ 0)
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ 7*(e*f).norm.natAbs := by
  obtain ⟨I,hi',h⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I,hi',?_⟩
  have hJ : IsPrimitiveRoot J 4 := by
    rw [IsPrimitiveRoot.iff (by decide)]
    exact ⟨by decide,by intro n hn ht; interval_cases n <;> decide⟩
  let ψ := (algebraMap (𝓞 K) K).comp (φ.comp (base e f))
  have hiψ : Function.Injective ψ := (IsFractionRing.injective _ _).comp
    (hi.comp (fun x y hxy => congrArg Cb.x hxy))
  have hr := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by decide : 2 < 4) (hJ.map_of_injective hiψ)
  have hdim := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hr,hd] at hdim
  rw [hd,show InfinitePlace.nrComplexPlaces K = 3 by omega] at h
  let d := (e*f).norm.natAbs
  have hD : Real.sqrt |(discr K:ℝ)| ≤ 216*d := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← Int.cast_abs]
    have hh := disc_bound φ hi hs hd hn
    have hh' : |discr K| ≤ (216*(d:ℤ))^2 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hh
    exact_mod_cast hh'
  have hp : (4/Real.pi)^3 ≤ (4/3.14 : ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (by gcongr; exact Real.pi_gt_d2.le) _
  have bound : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ 7*d := by
    refine h.trans ((mul_le_mul hp (mul_le_mul_of_nonneg_left hD (by positivity))
      (by positivity) (by positivity)).trans ?_)
    norm_num [Nat.factorial]
    linarith only [Nat.cast_nonneg (α:=ℝ) d]
  exact_mod_cast bound

def fifthClass (I : Ideal (𝓞 K)) : Prop :=
  ∀ h : I ∈ (Ideal (𝓞 K))⁰, ∃ x : ClassGroup (𝓞 K), x^5 = ClassGroup.mk0 ⟨I,h⟩

lemma fromSmall (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6) (hn : e*f ≠ 0)
    (h : ∀ P : Ideal (𝓞 K), Prime P → Ideal.absNorm P ≤ 7*(e*f).norm.natAbs → fifthClass P) :
    Nat.Coprime 5 (Fintype.card (ClassGroup (𝓞 K))) := by
  let N := 7*(e*f).norm.natAbs
  have aux (I : Ideal (𝓞 K)) : Ideal.absNorm I ≤ N → fifthClass I := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro _ h0; exact (mem_nonZeroDivisors_iff_ne_zero.mp h0 rfl).elim
    | h₂ I hu =>
      rw [Ideal.isUnit_iff] at hu
      subst I
      intro _ hh
      have hh1 : (⟨⊤,hh⟩ : (Ideal (𝓞 K))⁰) = 1 := Subtype.ext Ideal.one_eq_top.symm
      exact ⟨1,by rw [one_pow,hh1,map_one]⟩
    | h₃ I P hI hP ih =>
      intro hN hh
      have i := mem_nonZeroDivisors_of_ne_zero hI
      have p := mem_nonZeroDivisors_of_ne_zero hP.ne_zero
      rw [map_mul] at hN
      obtain ⟨x,hx⟩ := h P hP (le_trans (Nat.le_mul_of_pos_right _
        (Ideal.absNorm_pos_of_nonZeroDivisors ⟨I,i⟩)) hN) p
      obtain ⟨y,hy⟩ := ih (le_trans (Nat.le_mul_of_pos_left _
        (Ideal.absNorm_pos_of_nonZeroDivisors ⟨P,p⟩)) hN) i
      exact ⟨x*y,by rw [mul_pow,hx,hy,← map_mul]; rfl⟩
  have sur : Function.Surjective (fun x : ClassGroup (𝓞 K) => x^5) := by
    intro C
    obtain ⟨I,rfl,hh⟩ := smallClass φ hi hs hd hn C
    exact aux I hh I.property
  have hin := (Finite.injective_iff_surjective).mpr sur
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
  intro h5
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 5 h5
  have he : x=1 := hin (by change x^5=1^5; rw [one_pow,← hx,pow_orderOf_eq_one])
  rw [he,orderOf_one] at hx
  contradiction
end Cb


namespace Cb
def Short (e f : G) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : Cb e f →+* 𝓞 K),
    Module.finrank ℚ K = 6 → Function.Injective φ → (∀ x, ∃ y, φ y=3*x) →
    ∀ P : Ideal (𝓞 K), Prime P → Ideal.absNorm P ≤ 7*(e*f).norm.natAbs → fifthClass P
lemma lower {e f : G} (h : Short e f) (hne : e*f ≠ 0) : Required e f :=
  fun K _ _ φ hd hi hs => fromSmall φ hi hs hd hne (h K φ hd hi hs)

theorem reduceToSmallPrimes
    (h0 : Short ⟨-9,4⟩ ⟨1,0⟩) (h1 : Short ⟨-7,7⟩ ⟨1,0⟩)
    (h2 : Short ⟨0,-5⟩ ⟨1,-1⟩) (h3 : Short ⟨-1,0⟩ ⟨3,-1⟩)
    (h4 : Short ⟨-10,1⟩ ⟨1,0⟩) (h5 : Short ⟨-6,13⟩ ⟨1,-1⟩)
    (h6 : Short ⟨-3,14⟩ ⟨1,-1⟩) (h7 : Short ⟨2,-3⟩ ⟨1,0⟩)
    (h8 : Short ⟨-9,5⟩ ⟨1,0⟩) (h9 : Short ⟨-10,3⟩ ⟨1,0⟩) : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([776, 784, 800, 808, 820, 832, 848, 872] : List ℕ) →
    N b ≤ 3366101259563687 →
    a ^ 3 + b ^ 5 ≠ c ^ 19) :=
  reduceToClassNumbers
    (lower h0 (by decide)) (lower h1 (by decide))
    (lower h2 (by decide)) (lower h3 (by decide))
    (lower h4 (by decide)) (lower h5 (by decide))
    (lower h6 (by decide)) (lower h7 (by decide))
    (lower h8 (by decide)) (lower h9 (by decide))
end Cb


namespace Cb
open Ideal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
abbrev H (K : Type) [Field K] [NumberField K] :=
  Additive (ClassGroup (𝓞 K) ⧸ (powMonoidHom 5 : ClassGroup (𝓞 K) →* _).range)

def cl (I : Ideal (𝓞 K)) : H K := by
  classical
  exact if h : I ∈ (Ideal (𝓞 K))⁰ then
    Additive.ofMul (QuotientGroup.mk (ClassGroup.mk0 ⟨I,h⟩)) else 0

lemma cl_eq {I : Ideal (𝓞 K)} : cl I = 0 ↔ fifthClass I := by
  classical
  unfold cl fifthClass
  split
  next h =>
    change (QuotientGroup.mk (ClassGroup.mk0 ⟨I,h⟩) :
      (ClassGroup (𝓞 K) ⧸ (powMonoidHom 5 : ClassGroup (𝓞 K) →* _).range)) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun hh _ => hh,fun hh => hh h⟩
  next h => exact iff_of_true rfl (fun i => (h i).elim)

lemma cl_mul {I J : Ideal (𝓞 K)} (h : I*J ≠ 0) : cl (I*J) = cl I + cl J := by
  classical
  have i := mem_nonZeroDivisors_of_ne_zero (left_ne_zero_of_mul h)
  have j := mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul h)
  unfold cl
  rw [dite_eq_left (mem_nonZeroDivisors_of_ne_zero h),dite_eq_left i,dite_eq_left j]
  rw [show (⟨I*J,_⟩ : (Ideal (𝓞 K))⁰) = ⟨I,i⟩ * ⟨J,j⟩ from rfl,map_mul]
  rfl
lemma cl_one (x : 𝓞 K) : cl (span {x}) = 0 := by
  rw [cl_eq]
  intro h
  exact ⟨1,by rw [one_pow]; exact ((ClassGroup.mk0_eq_one_iff h).mpr ⟨x,rfl⟩).symm⟩
lemma five (x : H K) : (5:ℕ) • x = 0 := by
  obtain ⟨x,rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk x : ClassGroup (𝓞 K) ⧸ (powMonoidHom 5 : ClassGroup (𝓞 K) →* _).range)^5=1
  rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact ⟨x,rfl⟩

end
end Cb


namespace Cb
open Ideal
noncomputable section
variable {e f : G} {K : Type} [Field K] [NumberField K]

def pairI {R : Type} [CommRing R] (a b : R) : Ideal R := span {a} ⊔ span {b}
lemma firstI {R : Type} [CommRing R] (a b : R) : a ∈ pairI a b :=
  Ideal.mem_sup_left (mem_span_singleton_self a)
lemma secondI {R : Type} [CommRing R] (a b : R) : b ∈ pairI a b :=
  Ideal.mem_sup_right (mem_span_singleton_self b)

omit [NumberField K] in
lemma pairProd (a b c : 𝓞 K) (h : IsCoprime a b) :
    pairI (a*b) c = pairI a c * pairI b c := by
  have e : IsCoprime (pairI a c) (pairI b c) := by
    rw [isCoprime_iff_sup_eq]
    have h' := (isCoprime_span_singleton_iff _ _).mpr h
    exact top_unique ((isCoprime_iff_sup_eq.mp h').symm.le.trans (sup_le_sup le_sup_left le_sup_left))
  unfold pairI at *
  apply le_antisymm
  · apply sup_le
    · rw [← span_singleton_mul_span_singleton]
      exact Ideal.mul_mono le_sup_left le_sup_left
    · rw [mul_eq_inf_of_isCoprime e]
      exact le_inf le_sup_right le_sup_right
  · rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup,span_singleton_mul_span_singleton]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))

omit [NumberField K] in
lemma baseInj (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) :
    Function.Injective (φ.comp (base e f)) := hi.comp fun _ _ h => congrArg Cb.x h

abbrev Lab := G × G
def delta (e f r : G) : Cb e f := ⟨-r,1,0⟩
def col (φ : Cb e f →+* 𝓞 K) (t : Lab) :=
  pairI (φ (base e f t.1)) (φ (delta e f t.2))

lemma evalId (w : Cb e f) (r : G) :
    base e f f*w = base e f (f*(w.x+w.y*r)+w.z*r^2) +
      delta e f r * ⟨f*w.y+w.z*r,w.z,0⟩ := by
  have h (x : G) : base e f x = ⟨x,0,0⟩ := rfl
  apply Cb.eq <;> simp only [h,delta,times,plus] <;> ring

omit [NumberField K] in
lemma pairOne (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (p r s : G) (w : Cb e f)
    (hp : p ≠ 0) (hc : IsCoprime p s) (hf : IsCoprime p f)
    (hn : nm w=p*s) (hw : p ∣ f*(w.x+w.y*r)+w.z*r^2)
    (hd : base e f p ∣ delta e f r * adj w) :
    pairI (φ (base e f p)) (φ w) = col φ (p,r) := by
  let L := φ.comp (base e f)
  let y := φ (delta e f r)
  have aux (t x z : 𝓞 K) (h : IsCoprime (L p) t) (he : t*x ∈ pairI (L p) z) :
      x ∈ pairI (L p) z := by
    obtain ⟨u,v,hv⟩ := h
    rw [← one_mul x,← hv,add_mul,mul_assoc v,mul_right_comm u]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (firstI _ _)) (Ideal.mul_mem_left _ _ he)
  change pairI (L p) (φ w) = pairI (L p) y
  apply le_antisymm <;> apply sup_le le_sup_left <;> rw [span_singleton_le_iff_mem]
  · apply aux (L f) _ _ (hf.map L)
    change φ (base e f f) * φ w ∈ _
    rw [← map_mul,evalId _ r,map_add,map_mul]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (mem_span_singleton.mpr (map_dvd L hw)))
      (Ideal.mul_mem_right _ _ (secondI _ _))
  · apply aux (L s) _ _ (hc.map L)
    obtain ⟨z,hz⟩ := hd
    have H : L s * y = φ w * φ z := by
      apply mul_left_cancel₀ ((map_ne_zero_iff L (baseInj φ hi)).mpr hp)
      rw [← mul_assoc,← map_mul,← hn]
      change φ (base e f (nm w)) * φ (delta e f r) = φ (base e f p) * _
      simp only [← map_mul,← adj_id]
      rw [mul_right_comm,mul_assoc,hz,mul_left_comm w]
    rw [H]
    exact Ideal.mul_mem_right _ _ (secondI _ _)
end
end Cb


namespace Cb
open Ideal
variable {e f : G} {K : Type} [Field K] [NumberField K]

def dv (p x : G) : Bool :=
  let a := x * star p
  decide (p.norm ∣ a.re ∧ p.norm ∣ a.im)

lemma dvd_of (p x : G) (hp : p ≠ 0) (h : dv p x) : p ∣ x := by
  have hm := (mult p.norm (x*star p)).mpr (by unfold dv at h; unfold multiple; exact of_decide_eq_true h)
  rw [Zsqrtd.norm_eq_mul_conj] at hm
  exact (mul_dvd_mul_iff_right (star_ne_zero.mpr hp)).mp hm

lemma cp {x y : G} (h : Nat.Coprime x.norm.natAbs y.norm.natAbs) : IsCoprime x y := by
  have ht := (Int.isCoprime_iff_nat_coprime.mpr h).map (Int.castRingHom G)
  simp only [Int.coe_castRingHom,Zsqrtd.norm_eq_mul_conj] at ht
  exact ht.of_mul_left_left.of_mul_right_left

def total (l : List Lab) : G := (l.map Prod.fst).prod
def valid (w : Cb e f) (t : Lab) : Bool :=
  let p := t.1
  let r := t.2
  let z := delta e f r * adj w
  decide (p ≠ 0 ∧ (Nat.Coprime p.norm.natAbs f.norm.natAbs ∨ f = 1+(-J)*p)) &&
    dv p (f*(w.x+w.y*r)+w.z*r^2) && dv p z.x && dv p z.y && dv p z.z

def row (w : Cb e f) (l : List Lab) : Bool :=
  decide (nm w = total l ∧ nm w ≠ 0 ∧
    l.Pairwise (fun a b => Nat.Coprime a.1.norm.natAbs b.1.norm.natAbs)) && l.all (valid w)

omit [NumberField K] in
lemma getCol (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (w : Cb e f)
    (t : Lab) (h : valid w t) (s : G) (hs : IsCoprime t.1 s) (hn : nm w=t.1*s) :
    pairI (φ (base e f t.1)) (φ w) = col φ t := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,hf⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  have H : IsCoprime t.1 f := hf.elim cp fun h =>
    ⟨J,1,by rw [h];ring⟩
  apply pairOne φ hi _ _ s _ hp hs H hn (dvd_of _ _ hp h1)
  obtain ⟨x,hx⟩ := dvd_of _ _ hp h2
  obtain ⟨y,hy⟩ := dvd_of _ _ hp h3
  obtain ⟨z,hz⟩ := dvd_of _ _ hp h4
  refine ⟨⟨x,y,z⟩,?_⟩
  change _ = (⟨t.1,0,0⟩ : Cb e f)*⟨x,y,z⟩
  rw [times (⟨t.1,0,0⟩ : Cb e f)]
  apply Cb.eq <;> simp only [zero_mul,add_zero,mul_zero] <;> assumption

lemma cpTotal (x : G) (l : List Lab)
    (h : ∀ y ∈ l, Nat.Coprime x.norm.natAbs y.1.norm.natAbs) : IsCoprime x (total l) := by
  induction l with
  | nil => exact ⟨0,1,by simp [total]⟩
  | cons t l ih =>
    exact IsCoprime.mul_right (cp (h t List.mem_cons_self))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma relation (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (w : Cb e f) (l : List Lab) (h : row w l) :
    (l.map (fun t => cl (col φ t))).sum = 0 := by
  let P := φ.comp (base e f)
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hw,hn,pw⟩,hv⟩ := h
  have aux (s : G) (hs : IsCoprime s (total l)) (hw' : nm w=total l*s) :
      (l.map (fun t => cl (col φ t))).sum = cl (pairI (P (total l)) (φ w)) := by
    clear hw
    induction l generalizing s with
    | nil =>
      simp only [total,List.map_nil,List.prod_nil,map_one,pairI,span_singleton_one,
        top_sup_eq,List.sum_nil]
      simpa using (cl_one (K:=K) 1).symm
    | cons t l ih =>
      rw [List.pairwise_cons] at pw
      have hc := cpTotal _ _ pw.1
      have T : total (t::l) = t.1 * total l := rfl
      rw [T] at hs hw' ⊢
      have hm := hc.mul_right hs.of_mul_right_left.symm
      have E := getCol φ hi w t (hv _ List.mem_cons_self) _ hm (by rw [hw',mul_assoc])
      have nz : pairI (P t.1) (φ w) * pairI (P (total l)) (φ w) ≠ 0 := by
        rw [← pairProd _ _ _ (hc.map P),← map_mul]
        intro hz
        have mem := firstI (P (t.1 * total l)) (φ w)
        rw [hz] at mem
        have he := (map_eq_zero_iff P (baseInj φ hi)).mp mem
        exact hn (by rw [hw',he,zero_mul])
      rw [List.map_cons,List.sum_cons,map_mul,pairProd _ _ _ (hc.map P),cl_mul nz]
      change pairI (P t.1) (φ w) = _ at E
      rw [E,ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) pw.2 (t.1*s)
        (hc.mul_left hs.of_mul_right_right) (by rw [hw',mul_comm t.1, mul_assoc])]
  rw [aux 1 ⟨1,0,by simp⟩ (by rw [mul_one,hw]),← hw]
  change cl (pairI (φ (base e f (nm w))) (φ w)) = 0
  rw [← adj_id,map_mul,pairI,sup_eq_right.mpr ((span_singleton_le_iff_mem _).mpr
    (mem_span_singleton.mpr (dvd_mul_right _ _))),cl_one]
end Cb


namespace Cb
abbrev Entry := Lab × ℤ × ℤ
def empty : Entry := ((1,0),0,0)
def get (l : List Entry) (n : ℕ) := if n=0 then empty else l.getD (n-1) empty

def addRow {e f : G} (w : Cb e f) (s : Lab) (a b c : Entry) : Entry :=
  if row w [s,a.1,b.1,c.1] then
    (s,-(a.2+b.2+c.2)) else empty

def storeRow (e f : G) (l : List Entry) (n : ℕ) : Entry :=
  let a := get l (n/1099511627776 % 512)
  let b := get l (n/562949953421312 % 512)
  let c := get l (n/288230376151711744 % 512)
  let w : Cb e f := ⟨⟨(n % 64:ℕ)- (20:ℤ),(n/64 % 64:ℕ)-(20:ℤ)⟩,
    ⟨(n/4096 % 16:ℕ)-(8:ℤ),(n/65536 % 16:ℕ)-(8:ℤ)⟩,
    ⟨(n/1048576 % 16:ℕ)-(8:ℤ),(n/16777216 % 16:ℕ)-(8:ℤ)⟩⟩
  let s := a.1.1*b.1.1*c.1.1
  let d := nm w * star s
  let p := (⟨d.re / s.norm,d.im / s.norm⟩ : G)
  let r := n/268435456 % 4096
  addRow w (p,if p.im=0 then ⟨r % 64,r/64⟩ else ⟨r,0⟩) a b c

def runRows (e f : G) (l : List Entry) (d : List ℕ) :=
  d.foldl (fun t n => storeRow e f t n :: t) l

noncomputable section
variable {e f : G} {K : Type} [Field K] [NumberField K]
  (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
def sound (x y : H K) (a : Entry) : Prop :=
  cl (col φ a.1) = a.2.1 • x + a.2.2 • y

lemma empty_ok (x y : H K) : sound φ x y empty := by
  simp only [sound,empty,zero_smul,add_zero,col,pairI,map_one,Ideal.span_singleton_one,top_sup_eq]
  simpa using (cl_one (K:=K) 1)

variable {x y : H K} {l : List Entry}
lemma get_ok (h : ∀ a ∈ l, sound φ x y a) (n : ℕ) : sound φ x y (get l n) := by
  unfold get
  split
  · exact empty_ok _ _ _
  rw [List.getD_eq_getElem?_getD]
  cases e : l[n-1]? with
  | none => exact empty_ok _ _ _
  | some a => exact h a (List.mem_of_getElem? e)

include hi
lemma addOk (w : Cb e f) (s : Lab) (a b c : Entry)
    (ha : sound φ x y a) (hb : sound φ x y b) (hc : sound φ x y c) :
    sound φ x y (addRow w s a b c) := by
  unfold addRow
  split
  next h =>
    have r := relation φ hi _ _ h
    unfold sound at *
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,ha,hb,hc] at r
    simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,neg_smul,add_smul]
    rw [eq_neg_of_add_eq_zero_left r]
    abel
  next => exact empty_ok _ _ _

lemma store_ok (h : ∀ a ∈ l, sound φ x y a) (n : ℕ) :
    sound φ x y (storeRow e f l n) :=
  addOk φ hi _ _ _ _ _ (get_ok φ h _) (get_ok φ h _) (get_ok φ h _)

lemma run_ok (h : ∀ a ∈ l, sound φ x y a) (d : List ℕ) :
    ∀ a ∈ runRows e f l d, sound φ x y a := by
  induction d generalizing l with
  | nil => exact h
  | cons i d ih =>
    apply ih
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact store_ok φ hi h _
    · exact h _ ha

end
end Cb


namespace Cb
abbrev Pair := ℤ × ℤ
def stepEnd (e f : G) (l : List Entry) (a : ℕ × ℕ) : Pair :=
  let t := if a.1 = 0 then empty else storeRow e f l a.1
  let s := get l a.2
  if t.1 = s.1 then t.2-s.2 else 0

def proveBoth (x y : Pair) : Bool :=
  decide ((x.1*y.2-x.2*y.1).natAbs.Coprime 5)

def packed (e f : G) (i j : Lab) (d : List ℕ) :=
  runRows e f [(j,0,1),(i,1,0)] d

noncomputable section
variable {e f : G} {K : Type} [Field K] [NumberField K]
  (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
  {x y : H K} {l : List Entry}

def linV (x y : H K) (v : Pair) := v.1 • x + v.2 • y

lemma solve (a b : Pair) (h : proveBoth a b)
    (ha : linV x y a=0) (hb : linV x y b=0) : x=0 ∧ y=0 := by
  have hc : IsCoprime (a.1*b.2-a.2*b.1) (5:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (of_decide_eq_true h)
  obtain ⟨u,v,hu⟩ := hc
  have aux (z : H K) (hz : (a.1*b.2-a.2*b.1) • z=0) : z=0 := by
    have h5 : (5:ℤ) • z=0 := by exact_mod_cast five z
    calc
      _ = (u*(a.1*b.2-a.2*b.1)+v*5) • z := by rw [hu,one_smul]
      _ = 0 := by rw [add_smul,mul_smul,mul_smul,hz,h5,smul_zero,smul_zero,add_zero]
  constructor
  · apply aux
    calc
      _ = b.2 • linV x y a - a.2 • linV x y b := by unfold linV; module
      _ = 0 := by simp [ha,hb]
  · apply aux
    calc
      _ = a.1 • linV x y b - b.1 • linV x y a := by unfold linV; module
      _ = 0 := by simp [ha,hb]

include hi
lemma last_ok (h : ∀ a ∈ l, sound φ x y a) (a : ℕ × ℕ) :
    linV x y (stepEnd e f l a)=0 := by
  have H : sound φ x y (if a.1=0 then empty else storeRow e f l a.1) := by
    split
    · exact empty_ok _ _ _
    · exact store_ok φ hi h _
  have Gt := get_ok φ h a.2
  unfold sound at H Gt
  unfold stepEnd
  dsimp only
  by_cases he : (if a.1=0 then empty else storeRow e f l a.1).1 = (get l a.2).1
  · rw [ite_eq_left he]
    rw [he,Gt] at H
    simp only [linV,Prod.fst_sub,Prod.snd_sub,sub_smul]
    rw [sub_add_sub_comm, H, sub_self]
  · rw [ite_eq_right he]; simp [linV]

lemma kill (i j : Lab) (d : List ℕ) (a b : ℕ × ℕ)
    (h : proveBoth (stepEnd e f (packed e f i j d) a) (stepEnd e f (packed e f i j d) b)) :
    ∀ s ∈ packed e f i j d, cl (col φ s.1)=0 := by
  let x := cl (col φ i)
  let y := cl (col φ j)
  have H : ∀ s ∈ packed e f i j d, sound φ x y s := by
    apply run_ok φ hi
    intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> simp [sound,x,y]
  obtain ⟨hx,hy⟩ := solve _ _ h (last_ok φ hi H a) (last_ok φ hi H b)
  intro s hs
  have ht := H s hs
  unfold sound at ht
  simpa only [hx,hy,smul_zero,add_zero] using ht

end
end Cb


namespace Cb
noncomputable section
open Ideal
variable {K : Type} [Field K] [NumberField K] {e f : G}
structure Least (P : Ideal (𝓞 K)) : Prop where
  pr : Prime P
  nz : cl P ≠ 0
  min : ∀ J : Ideal (𝓞 K), cl J ≠ 0 → absNorm P ≤ absNorm J

lemma clzero : cl (0 : Ideal (𝓞 K))=0 := by
  rw [cl_eq];intro h;exact (mem_nonZeroDivisors_iff_ne_zero.mp h rfl).elim
lemma clbig {P : Ideal (𝓞 K)} (h : cl P ≠ 0) : 1 < absNorm P := by
  have hp : absNorm P ≠ 0 := fun hz => h (by rw [absNorm_eq_zero_iff.mp hz];exact clzero)
  have hn : absNorm P ≠ 1 := fun hz => h (by rw [absNorm_eq_one_iff.mp hz];simpa using cl_one (K:=K) 1)
  omega

lemma least {I : Ideal (𝓞 K)} (h : cl I ≠ 0) :
    ∃ P : Ideal (𝓞 K), Least P ∧ absNorm P ≤ absNorm I := by
  classical
  have h0 : ∃ n : ℕ, ∃ J : Ideal (𝓞 K), cl J ≠ 0 ∧ absNorm J = n := ⟨_,I,h,rfl⟩
  obtain ⟨P,hp,he⟩ := Nat.find_spec h0
  have m (J : Ideal (𝓞 K)) (hj : cl J ≠ 0) : absNorm P ≤ absNorm J :=
    he.le.trans (Nat.find_min' h0 ⟨_,hj,rfl⟩)
  refine ⟨P,⟨?_,hp,m⟩,m _ h⟩
  apply Irreducible.prime
  refine ⟨fun hu => (clbig hp).ne' (absNorm_eq_one_iff.mpr (isUnit_iff.mp hu)),?_⟩
  intro a b hab
  have hn : a*b ≠ 0 := fun h' => hp (by rw [hab,h']; exact clzero)
  have ht := cl_mul hn
  rw [← hab] at ht
  have heq : absNorm P = absNorm a * absNorm b := by rw [hab,map_mul]
  by_cases ha : cl a = 0
  · rw [ha,zero_add] at ht
    have hb := ht ▸ hp
    have hh := m b hb
    rw [heq] at hh
    have h1 : absNorm a ≤ 1 := by nlinarith [clbig hb]
    have ht := clbig hp
    exact .inl (isUnit_iff.mpr (absNorm_eq_one_iff.mp (by
      have hn : absNorm a ≠ 0 := by intro hz;rw [hz,zero_mul] at heq;omega
      omega)))
  · have hh := m a ha
    rw [heq] at hh
    have hb : absNorm b ≠ 0 := by intro hz; exact (right_ne_zero_of_mul hn) (absNorm_eq_zero_iff.mp hz)
    have h1 : absNorm b ≤ 1 := by nlinarith [clbig ha]
    exact .inr (isUnit_iff.mpr (absNorm_eq_one_iff.mp (by omega)))

lemma bigField {k L : Type} [Field k] [Field L] [Finite L] (f : k →+* L)
    (h : ¬Function.Surjective f) : Nat.card k * Nat.card k ≤ Nat.card L := by
  obtain ⟨v,hv⟩ := not_forall.mp h
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun t : k × k => f t.1+f t.2*v)
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change f a+f b*v = f c+f d*v at h
  by_cases ht : d=b
  · subst d
    exact Prod.ext (f.injective (add_right_cancel h)) rfl
  exfalso
  apply hv
  refine ⟨(a-c)/(d-b),?_⟩
  rw [map_div₀,map_sub,map_sub,div_eq_iff (sub_ne_zero.mpr (f.injective.ne ht))]
  linear_combination h

lemma gsize (p : G) : Nat.card (G ⧸ span {p}) = p.norm.natAbs := by
  let _ : Module.Finite ℤ G := Module.Finite.equiv gcoord.symm
  let _ : Module.Free ℤ G := Module.Free.of_equiv gcoord.symm
  rw [← absNorm_eq_natCard,absNorm_span_singleton,gnorm]

variable {P : Ideal (𝓞 K)} (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
  (hs : ∀ x, ∃ y, φ y=3*x) (hd : Module.finrank ℚ K = 6)
abbrev gpMap (φ : Cb e f →+* 𝓞 K) := φ.comp (base e f)

lemma below (h : Least P) :
    ∃ p : G, Prime p ∧ span {p} = comap (gpMap φ) P := by
  have hP := isPrime_of_prime h.pr
  let I := comap (gpMap φ) P
  obtain ⟨p,hp⟩ := (inferInstance : I.IsPrincipal)
  change I=span {p} at hp
  have hmp : (absNorm P:G) ∈ I := by
    change gpMap φ (absNorm P:G) ∈ P
    rw [map_natCast]
    exact absNorm_mem P
  have hx : p ≠ 0 := by
    intro hz
    rw [hp,hz,span_singleton_eq_bot.mpr rfl] at hmp
    have hx' : absNorm P=0 := Nat.cast_eq_zero.mp (show (absNorm P:G)=0 from hmp)
    have := clbig h.nz
    omega
  exact ⟨p,(span_singleton_prime hx).mp (hp ▸ comap_isPrime (gpMap φ) P),hp.symm⟩

include hi hs hd
lemma baseNorm (p : G) : absNorm (span {gpMap φ p}) = p.norm.natAbs^3 := by
  rw [absNorm_span_singleton]
  have hh := (transfer φ hi hs hd (base e f p)).2
  rw [RingHom.comp_apply,hh]
  change (nm (⟨p,0,0⟩:Cb e f)).norm.natAbs = _
  simp [nm,show (p^3).norm=p.norm^3 from map_pow Zsqrtd.normMonoidHom _ _,
    Int.natAbs_pow]

lemma residue (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P) :
    absNorm P = p.norm.natAbs ∧ Function.Surjective ((Ideal.Quotient.mk P).comp (gpMap φ)) := by
  have hP := (isPrime_of_prime h.pr).isMaximal h.pr.ne_zero
  have hp' := ((span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt span_singleton_eq_bot.mp hp.ne_zero)
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field (span {p})
  let g := quotientMap P (gpMap φ) hb.le
  have card := Nat.card_le_card_of_injective g g.injective
  rw [gsize,← absNorm_eq_natCard] at card
  by_cases hg : Function.Surjective g
  · have he := Nat.card_congr (Equiv.ofBijective g ⟨g.injective,hg⟩)
    rw [gsize,← absNorm_eq_natCard] at he
    refine ⟨he.symm,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := hg y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨z,rfl⟩
  have ht := bigField g hg
  rw [gsize,← absNorm_eq_natCard] at ht
  have hpP : gpMap φ p ∈ P := by
    change p ∈ comap (gpMap φ) P
    rw [← hb]
    exact mem_span_singleton_self _
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hpP)
  have hn : P*I ≠ 0 := by
    rw [← hI]
    exact mt span_singleton_eq_bot.mp (map_ne_zero_iff _ (baseInj φ hi) |>.mpr hp.ne_zero)
  have H := cl_mul hn
  rw [← hI,cl_one] at H
  have hi' : cl I ≠ 0 := by intro hz; rw [hz,add_zero] at H; exact h.nz H.symm
  have hiN := h.min I hi'
  have hn' := baseNorm φ hi hs hd p
  rw [hI,map_mul] at hn'
  have hq : p.norm.natAbs > 1 := by
    have ht' := clbig h.nz
    by_contra! ha
    have hh := Nat.pow_le_pow_left ha 3
    have hi'' := clbig hi'
    nlinarith
  have hq' : p.norm.natAbs*p.norm.natAbs ≤ absNorm I := ht.trans hiN
  have ht'' := Nat.mul_le_mul ht hq'
  rw [hn'] at ht''
  exact False.elim ((pow_lt_pow_right₀ hq (by decide : 3<4)).not_ge (by convert ht'' using 1;ring))

omit [NumberField K] hi hs hd in
lemma vanish_base (p : G) (hb : span {p}=comap (gpMap φ) P) (x : G) :
    gpMap φ x ∈ P ↔ p ∣ x := by
  rw [← mem_comap,← hb,mem_span_singleton]

omit hi hs hd in
lemma sameIdeal {I J : Ideal (𝓞 K)} (h : I ≤ J) (hN : absNorm I = absNorm J) (hn : J ≠ ⊥) :
    I = J := by
  obtain ⟨t,rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at hN
  have ht : absNorm t = 1 := mul_left_cancel₀ (absNorm_eq_zero_iff.not.mpr hn)
    (hN.trans (mul_one _).symm)
  rw [absNorm_eq_one_iff.mp ht,← Ideal.one_eq_top,mul_one]

omit hi hs hd in
lemma three_cl (h : Least P) (x : 𝓞 K) (hx : P^3 = span {x}) : False := by
  have H := cl_one x
  rw [← hx,pow_succ,sq,cl_mul (mul_ne_zero (mul_ne_zero h.pr.ne_zero h.pr.ne_zero) h.pr.ne_zero),
    cl_mul (mul_ne_zero h.pr.ne_zero h.pr.ne_zero)] at H
  have h5 := five (cl P)
  apply h.nz
  calc
    _ = (cl P + cl P + cl P) + (cl P + cl P + cl P) - (5:ℕ) • cl P := by abel
    _ = 0 := by rw [h5,H];simp

lemma ramElim (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (x y : 𝓞 K) (hx : x^3=gpMap φ p * y) (hy : y ∉ P) : False := by
  have hm := isPrime_of_prime h.pr
  have h1 := (vanish_base φ p hb p).mpr dvd_rfl
  have h2 : x ∈ P := (hm.pow_mem_iff_mem 3 (by decide)).mp
    (by rw [hx];exact Ideal.mul_mem_right _ _ h1)
  have cp : IsCoprime P (span {y}) := by
    rw [isCoprime_iff_sup_eq]
    by_contra hn
    have ht := (hm.isMaximal h.pr.ne_zero).eq_of_le hn (show P ≤ P ⊔ span {y} from le_sup_left)
    exact hy ((span_singleton_le_iff_mem _).mp (le_trans le_sup_right ht.ge))
  have h3 : P^3 ∣ span {gpMap φ p} := by
    apply cp.pow_left.dvd_of_dvd_mul_right
    rw [span_singleton_mul_span_singleton,← hx,← span_singleton_pow]
    exact pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr h2)) _
  apply three_cl h (gpMap φ p)
  symm
  apply sameIdeal (Ideal.dvd_iff_le.mp h3)
  · rw [baseNorm φ hi hs hd,map_pow,(residue φ hi hs hd h p hp hb).1]
  · exact pow_ne_zero _ h.pr.ne_zero

end
end Cb


namespace Cb
open Ideal
noncomputable section
variable {K : Type} [Field K] [NumberField K] {e f : G}
  {P : Ideal (𝓞 K)} (φ : Cb e f →+* 𝓞 K)

lemma minNorm (p : G) (hp : Prime p) (I : Ideal (𝓞 K))
    (hin : Function.Injective φ) (hm : gpMap φ p ∈ I) (hn : I ≠ ⊤) :
    p.norm.natAbs ≤ absNorm I := by
  have hp' := ((span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt span_singleton_eq_bot.mp hp.ne_zero)
  let _ := Ideal.Quotient.field (span {p})
  let _ : Nontrivial (𝓞 K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hn
  let g := quotientMap I (gpMap φ) (I:=span {p}) ((span_singleton_le_iff_mem _).mpr hm)
  have hi : I ≠ ⊥ := by
    intro h
    rw [h] at hm
    exact hp.ne_zero ((map_eq_zero_iff _ (baseInj φ hin)).mp hm)
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hi
  rw [absNorm_eq_natCard,← gsize]
  exact Nat.card_le_card_of_injective g g.injective

omit [NumberField K] in
lemma cubePair (x y : 𝓞 K) (h : x ∣ y^3) : pairI x y ^ 3 ≤ span {x} := by
  let I : Ideal (𝓞 K) := span {x}
  let J : Ideal (𝓞 K) := span {y}
  change (I ⊔ J)^3 ≤ I
  have aux : J^3 ≤ I := by
    unfold I J
    rw [span_singleton_pow,span_singleton_le_iff_mem,mem_span_singleton];exact h
  rw [pow_succ,sq] at aux ⊢
  rw [Ideal.sup_mul,Ideal.sup_mul,Ideal.mul_sup J,Ideal.sup_mul]
  exact sup_le (Ideal.mul_le_left.trans Ideal.mul_le_left)
    (sup_le (Ideal.mul_le_left.trans Ideal.mul_le_right)
      (by rw [Ideal.mul_sup];exact sup_le Ideal.mul_le_right aux))

lemma lowElim (hin : Function.Injective φ) (h : Least P) (p : G) (hp : Prime p)
    (n : absNorm P=p.norm.natAbs) (hb : gpMap φ p ∈ P)
    (N : absNorm (span {gpMap φ p})=p.norm.natAbs^3)
    (x : 𝓞 K) (hx : gpMap φ p ∣ x^3) (hx' : x ≠ 0)
    (hs : absNorm (span {x}) < p.norm.natAbs^3) : False := by
  let A := gpMap φ p
  let I := pairI A x
  have h1 : A ∈ I := firstI _ _
  have h2 : x ∈ I := secondI _ _
  have hi : I ≤ P := by
    apply sup_le ((span_singleton_le_iff_mem _).mpr hb)
    apply (span_singleton_le_iff_mem _).mpr
    exact ((isPrime_of_prime h.pr).pow_mem_iff_mem 3 (by decide)).mp
      (Ideal.mem_of_dvd _ hx hb)
  have h0 : I ≠ 0 := by intro hh; rw [hh] at h2;exact hx' h2
  obtain ⟨R,hR⟩ := Ideal.dvd_iff_le.mpr hi
  obtain ⟨S,hS⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr h1)
  obtain ⟨T,hT⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr h2)
  have hN : absNorm I = p.norm.natAbs * absNorm R := by rw [hR,map_mul,n]
  have hP : 1 < p.norm.natAbs := n ▸ clbig h.nz
  by_cases hr : R=⊤
  · have iP : I=P := by rw [hR,hr,← Ideal.one_eq_top,mul_one]
    apply three_cl h A
    rw [← iP]
    exact sameIdeal (cubePair _ _ hx) (by rw [map_pow,N,iP,n]) (by
      intro hz; rw [hz,absNorm_bot] at N;omega)
  have hR' := minNorm φ p hp R hin ((show I ≤ R by rw [hR];exact Ideal.mul_le_right) h1) hr
  have BIG : p.norm.natAbs ^ 2 ≤ absNorm I := by rw [hN,sq];gcongr
  have hsn : absNorm I * absNorm S=p.norm.natAbs^3 := by rw [← map_mul,← hS];exact N
  have htn : absNorm I * absNorm T<p.norm.natAbs^3 := by rw [← map_mul,← hT];exact hs
  have hT' : cl T = 0 := by
    by_contra ht
    have ht' := h.min T ht
    rw [n] at ht'
    exact htn.not_ge (by rw [pow_succ];exact Nat.mul_le_mul BIG ht')
  have hI : cl I=0 := by
    have hE := cl_one x
    rw [hT,cl_mul (by rw [← hT];exact mt span_singleton_eq_bot.mp hx'),hT',add_zero] at hE
    exact hE
  have hsnz : S ≠ ⊤ := by
    intro ht
    rw [ht,← Ideal.one_eq_top,map_one,mul_one] at hsn
    have hv : 0 < absNorm T := Nat.pos_of_ne_zero (fun hz =>
      hx' (span_singleton_eq_bot.mp (by rw [hT,absNorm_eq_zero_iff.mp hz];simp)))
    rw [hsn] at htn
    exact htn.not_ge (Nat.le_mul_of_pos_right _ hv)
  have hS1 : S.IsMaximal ∧ absNorm S = p.norm.natAbs ∧ I ≤ S := by
    have sm : A ∈ S := (show I*S ≤ S from Ideal.mul_le_right) (by rw [← hS];exact mem_span_singleton_self _)
    have hl : absNorm S ≤ p.norm.natAbs := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega) 2 : 0 < p.norm.natAbs ^ 2)
      rw [← pow_succ]
      exact (Nat.mul_le_mul_right _ BIG).trans hsn.le
    obtain ⟨M,hM,hMS⟩ := Ideal.exists_le_maximal S hsnz
    have hs0 : S ≠ ⊥ := by intro ht;rw [ht,absNorm_bot,mul_zero] at hsn;exact (pow_ne_zero 3 (by omega)) hsn.symm
    have hm := minNorm φ p hp M hin (hMS sm) hM.ne_top
    have eq := sameIdeal hMS ((hl.trans hm).antisymm
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hs0))
        (absNorm_dvd_absNorm_of_le hMS)))
      (by intro hz;exact hs0 (le_bot_iff.mp (hz ▸ hMS)))
    subst M
    refine ⟨hM,hl.antisymm hm,?_⟩
    apply sup_le ((span_singleton_le_iff_mem _).mpr sm)
    exact (span_singleton_le_iff_mem _).mpr ((hM.isPrime.pow_mem_iff_mem 3 (by decide)).mp
      (Ideal.mem_of_dvd _ hx sm))
  obtain ⟨hM,hns,hIS⟩ := hS1
  have sn : S ≠ 0 := by intro hh;rw [hh,map_zero] at hns;omega
  have hz : cl S = 0 := by
    have t := cl_one A
    rw [hS,cl_mul (mul_ne_zero h0 sn),hI,zero_add] at t
    exact t
  have hrn : absNorm R=p.norm.natAbs := by
    rw [hN,hns,mul_right_comm,show p.norm.natAbs^3=p.norm.natAbs*p.norm.natAbs*p.norm.natAbs by ring] at hsn
    exact mul_left_cancel₀ (by positivity) hsn
  rw [hR] at hIS
  rcases (prime_of_isPrime sn hM.isPrime).dvd_or_dvd (Ideal.dvd_iff_le.mpr hIS) with h'|h'
  · exact h.nz ((congrArg cl (sameIdeal (Ideal.dvd_iff_le.mp h') (n.trans hns.symm) sn)).trans hz)
  · have er := sameIdeal (Ideal.dvd_iff_le.mp h') (hrn.trans hns.symm) sn
    rw [hR,cl_mul (by rw [← hR]; exact h0),er,hz,add_zero] at hI
    exact h.nz hI
end
end Cb


namespace Cb
open Ideal
variable {K : Type} [Field K] [NumberField K] {e f : G} {P : Ideal (𝓞 K)}
 (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (hs : ∀ x, ∃ y, φ y=3*x)
 (hd : Module.finrank ℚ K = 6)

lemma threePrime : Prime (3 : G) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr rfl

include hi hs hd

lemma avoidThree (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (r : G) (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs ∧ (e*f^2-r^3).norm.natAbs < 729) :
    ¬ p ∣ 3 := by
  intro hc
  have h3 : span ({(3:G)}:Set G)=comap (gpMap φ) P := by
    rw [← hb]
    apply (span_singleton_prime threePrime.ne_zero |>.mpr threePrime |>.isMaximal
      (mt span_singleton_eq_bot.mp threePrime.ne_zero)).eq_of_le
        (mt Ideal.isUnit_iff.mpr (by simpa [Ideal.span_singleton_eq_top] using hp.not_isUnit))
    rw [span_singleton_le_iff_mem,mem_span_singleton]
    exact hc
  let w := delta e f r
  have H : absNorm (span {φ w})=(e*f^2-r^3).norm.natAbs := by
    rw [absNorm_span_singleton,(transfer φ hi hs hd _).2,
      show nm w=e*f^2-r^3 by unfold w delta nm; simp; ring]
  have nz : φ w ≠ 0 := by
    intro hh
    rw [hh,span_singleton_eq_bot.mpr rfl,absNorm_bot] at H
    omega
  apply lowElim φ hi h _ threePrime (residue φ hi hs hd h _ threePrime h3).1
    ((vanish_base φ _ h3 _).mpr dvd_rfl) (baseNorm φ hi hs hd _) (φ w) _ nz
    (by rw [H];exact hn.2)
  have hr' : (3:G) ∣ e*f^2-r^3 := by simpa using (mult _ _).mpr hr
  let u : Cb e f := ⟨0,1,0⟩
  have hw : w=u-base e f r := by
    change (⟨-r,1,0⟩:Cb e f)=u-⟨r,0,0⟩
    apply Cb.eq <;> simp [u,sub_eq_add_neg,plus,opp]
  have hp3 : base e f 3 ∣ u^3-(base e f r)^3 := by
    rw [cubeU,← map_pow,← map_sub]
    exact map_dvd _ hr'
  rw [← map_pow,hw]
  apply map_dvd φ
  convert dvd_add hp3 (dvd_mul_right (base e f 3) (u*base e f r^2-u^2*base e f r)) using 1
  rw [map_ofNat (base e f)]
  ring

lemma avoidEF (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (sqf : Squarefree (e*f)) : ¬ p ∣ e*f := by
  have aux (a b : G) (t : Cb e f) (ht : t^3=base e f (a*b^2))
      (hsq : Squarefree (a*b)) (ha : p ∣ a) : False := by
    obtain ⟨c,rfl⟩ := ha
    have hn : ¬p ∣ c*b := by
      intro hx
      obtain ⟨d,hd'⟩ := hx
      exact hp.not_isUnit (hsq p ⟨d, by rw [mul_assoc,hd',← mul_assoc]⟩)
    have hn' : ¬p ∣ c*b^2 := by
      rw [sq,← mul_assoc,hp.dvd_mul]
      exact fun h => h.elim hn (fun h => hn (dvd_mul_of_dvd_right h _))
    exact ramElim φ hi hs hd h p hp hb (φ t) (gpMap φ (c*b^2))
      (by rw [← map_pow,ht,← map_mul,← mul_assoc]; rfl)
      (fun H => hn' ((vanish_base φ _ hb _).mp H))
  rw [hp.dvd_mul]
  exact fun h => h.elim (aux e f _ (cubeU e f) sqf)
    (aux f e _ (cubeV e f) (mul_comm e f ▸ sqf))
end Cb


namespace Cb
open Ideal
def meets (e f p : G) (l : List Entry) :=
  ∀ (L : Type) [Field L] [Finite L] (F : G →+* L) (u : L), (∀ z, F z = 0 ↔ p ∣ z) →
    Nat.card L=p.norm.natAbs → u^3=F (e*f^2) →
    ∃ t ∈ l, t.1.1=p ∧ F t.1.2 = u

variable {K : Type} [Field K] [NumberField K] {e f : G} {P : Ideal (𝓞 K)}
 (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ) (hs : ∀ x, ∃ y, φ y=3*x)
 (hd : Module.finrank ℚ K = 6)

omit [NumberField K] in
include hs in
lemma identify (p r : G) (hb : span {p}=comap (gpMap φ) P)
    (hc : IsCoprime p (3*f)) (ht : φ (delta e f r) ∈ P) :
    col φ (p,r) = P := by
  let B := gpMap φ
  let I := col φ (p,r)
  have H : I ≤ P := sup_le ((span_singleton_le_iff_mem _).mpr
    ((vanish_base φ p hb _).mpr dvd_rfl)) ((span_singleton_le_iff_mem _).mpr ht)
  apply le_antisymm H
  intro y hy
  obtain ⟨w,hw⟩ := hs y
  let q := f*(w.x+w.y*r)+w.z*r^2
  let t : Cb e f := ⟨f*w.y+w.z*r,w.z,0⟩
  have hE : B (3*f)*y = B q + φ (delta e f r)*φ t := by
    rw [map_mul,map_ofNat,mul_comm (3:𝓞 K),mul_assoc,← hw]
    change φ (base e f f)*φ w = _ + _
    rw [← map_mul,evalId _ r,map_add,map_mul]
    rfl
  have hm : φ (delta e f r)*φ t ∈ I := Ideal.mul_mem_right _ _ (secondI _ _)
  have hpq : p ∣ q := (vanish_base φ p hb _).mp (show B q ∈ P by
    rw [← add_sub_cancel_right (B q) (φ (delta e f r)*φ t),← hE]
    exact P.sub_mem (P.mul_mem_left _ hy) (H hm))
  have hq : B q ∈ I := Ideal.mem_sup_left (mem_span_singleton.mpr (map_dvd B hpq))
  have hh : B (3*f)*y ∈ I := hE.symm ▸ I.add_mem hq hm
  obtain ⟨u,v,hc'⟩ := hc.map B
  rw [← one_mul y,← hc',add_mul,mul_right_comm u,mul_assoc v]
  exact I.add_mem (I.mul_mem_left _ (firstI _ _)) (I.mul_mem_left _ hh)

include hi hs hd
lemma elimPrime (h : Least P) (p : G) (hp : Prime p) (hb : span {p}=comap (gpMap φ) P)
    (l : List Entry) (hc : IsCoprime p (3*f)) (all : ∀ t ∈ l, cl (col φ t.1)=0)
    (hL : meets e f p l) : False := by
  have HM := (isPrime_of_prime h.pr).isMaximal h.pr.ne_zero
  let _ := Ideal.Quotient.field P
  let F := (Ideal.Quotient.mk P).comp (gpMap φ)
  let u := (⟨0,1,0⟩ : Cb e f)
  let U := Ideal.Quotient.mk P (φ u)
  have H : U^3=F (e*f^2) := by
    unfold U u
    rw [← map_pow,← map_pow,cubeU]
    rfl
  have hz (z : G) : F z=0 ↔ p ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans (vanish_base φ p hb z)
  obtain ⟨⟨⟨q,r⟩,v⟩,ht,hq,hr⟩ := hL _ F U hz
    (by rw [← Ideal.absNorm_eq_natCard]; exact (residue φ hi hs hd h p hp hb).1) H
  change q=p at hq
  subst q
  have hδ : φ (delta e f r) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have he : delta e f r=u-base e f r := by
      change (⟨-r,1,0⟩:Cb e f)=u-⟨r,0,0⟩
      apply Cb.eq <;> simp [u,sub_eq_add_neg,plus,opp]
    rw [he,map_sub,map_sub,sub_eq_zero]
    exact hr.symm
  exact h.nz (by rw [← identify φ hs _ _ hb hc hδ];exact all ((p,r),v) ht)

end Cb


namespace Cb
lemma dvIff {p z : G} (hp : p ≠ 0) : dv p z = true ↔ p ∣ z := by
  refine ⟨dvd_of p z hp,fun h => ?_⟩
  have ht := (mult p.norm (z*star p)).mp (by
    rw [Zsqrtd.norm_eq_mul_conj]; exact mul_dvd_mul h dvd_rfl)
  exact decide_eq_true ht

def fp (d : G) : ℕ → ℕ → G
  | 0,_ => 1
  | k+1,n => let t := fp d k (n/2)
             t*t*(if n % 2=0 then 1 else d)

lemma powFp (d : G) (n k : ℕ) (h : n < 2^k) : fp d k n = d^n := by
  induction k generalizing n with
  | zero => rw [fp,show n=0 by simp at h;omega,pow_zero]
  | succ k ih =>
    rw [pow_succ] at h
    rw [fp,ih _ (by omega)]
    split
    · rw [mul_one,← pow_add]; congr 1;omega
    · rw [← pow_add,← pow_succ];congr 1;omega

def rootsOK (p d : G) (s : List G) : Bool :=
  let q := p.norm.natAbs
  match s with
  | [] => decide (q=3*(q/3)+1 ∧ q/3 < 2^10) && !dv p (fp d 10 (q/3)-1)
  | [x] => decide (q=3*(q/3)+2) && dv p (x^3-d)
  | [x,y,z] => dv p (x+y+z) && dv p (x*y+y*z+z*x) && dv p (x*y*z-d)
  | _ => false

set_option maxHeartbeats 800000 in
lemma hit {p d : G} (hp : p ≠ 0) (L : Type) [Field L] [Finite L] (F : G →+* L)
    (u : L) (hz : ∀ z, F z=0 ↔ p ∣ z) (hq : Nat.card L=p.norm.natAbs)
    (hu : u^3=F d) (hu0 : F d ≠ 0) (s : List G) (h : rootsOK p d s) :
    ∃ r ∈ s, F r=u := by
  let _ := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card] at hq
  have dd {a : G} : dv p a = true ↔ F a=0 := (dvIff hp).trans (hz _).symm
  have e (v : L) (hv : v^3=F d) : v^(p.norm.natAbs-1)=1 := by
    rw [← hq]
    exact FiniteField.pow_card_sub_one_eq_one _ (by intro he; rw [he] at hv; simp [← hv] at hu0)
  unfold rootsOK at h
  dsimp only at h
  split at h
  next =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    rw [powFp _ _ _ h.1.2] at h
    have ht := e u hu
    rw [show p.norm.natAbs-1=3*(p.norm.natAbs/3) by omega,pow_mul,hu] at ht
    have hv := dd.mpr (show F (d^(p.norm.natAbs/3)-1)=0 by rw [map_sub,map_one,map_pow,ht,sub_self])
    simp [hv] at h
  next x =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,dd,map_sub,map_pow,sub_eq_zero] at h
    have aux (v : L) (hv : v^3=F d) : v=(F d)^(2*(p.norm.natAbs/3)+1) := by
      rw [← hv,← pow_mul,show 3*(2*(p.norm.natAbs/3)+1)=(p.norm.natAbs-1)*2+1 by omega,
        pow_succ,pow_mul,e v hv,one_pow,one_mul]
    exact ⟨x,by simp,(aux _ h.2).trans (aux _ hu).symm⟩
  next x y z =>
    simp only [Bool.and_eq_true,dd,map_sub,map_add,map_mul,sub_eq_zero] at h
    have H : (u-F x)*(u-F y)*(u-F z) = 0 := by
      linear_combination hu - u^2*h.1.1 + u*h.1.2 - h.2
    simp only [mul_eq_zero,sub_eq_zero] at H
    rcases H with (a|a)|a
    · exact ⟨x,by simp,a.symm⟩
    · exact ⟨y,by simp,a.symm⟩
    · exact ⟨z,by simp,a.symm⟩
  · contradiction

def look (p : G) (l : List Entry) : List G :=
  (l.filter (fun t => t.1.1 == p)).map fun t => t.1.2

def present (e f : G) (N : ℕ) (l : List Entry) (p : G) :=
  let q := p.norm.natAbs
  if q ≤ 1 ∨ N < q then true
  else !dv p q.minFac || decide (q ≠ q.minFac ∧ q.minFac % 4 ≠ 3) ||
    dv p (3*e*f) || rootsOK p (e*f^2) (look p l)

lemma findRoot {e f p : G} (hp : Prime p) (N : ℕ) (hn : p.norm.natAbs ≤ N)
    (h : ¬p ∣ 3*e*f) (l : List Entry) (hok : present e f N l p) : meets e f p l := by
  intro L _ _ F u hz hq hu
  let _ := Fintype.ofFinite L
  obtain ⟨m,hm,k,hp',hk⟩ := FiniteField.card' L
  rw [Nat.card_eq_fintype_card,hk] at hq
  have hm' : p.norm.natAbs.minFac=m := by
    rw [← hq]
    have ht : 1 < m^(k:ℕ) := one_lt_pow₀ hp'.one_lt k.ne_zero
    have hmin := Nat.minFac_prime ht.ne'
    exact (Nat.prime_dvd_prime_iff_eq hmin hp').mp (hmin.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hh : 1 < p.norm.natAbs := hq ▸ one_lt_pow₀ hp'.one_lt k.ne_zero
  have hd : dv p (p.norm.natAbs.minFac:G)=true :=
    (dvIff hp.ne_zero).mpr ((hz _).mp (by rw [hm',map_natCast,CharP.cast_eq_zero L m]))
  have sk : ¬ (p.norm.natAbs ≠ p.norm.natAbs.minFac ∧ p.norm.natAbs.minFac % 4 ≠ 3) := by
    rw [hm']
    rintro ⟨he,hh'⟩
    have h2 : m^2 ≤ p.norm.natAbs := by
      have hk' : 2 ≤ (k:ℕ) := by
        have ht := k.pos
        by_contra! he'
        rw [show (k:ℕ)=1 by omega,pow_one] at hq
        exact he hq.symm
      exact (Nat.pow_le_pow_right hp'.pos hk').trans hq.le
    have hy := (dvIff hp.ne_zero).mp hd
    rw [hm'] at hy
    obtain ⟨y,hy⟩ := hy
    have hm0 : ((m:G).norm).natAbs=m^2 := by simp [Zsqrtd.norm_natCast,Int.natAbs_mul,sq]
    have hx := (Nat.cast_ne_zero.mpr hp'.ne_zero : (m:G) ≠ 0)
    rw [hy] at hx hm0
    rw [Zsqrtd.norm_mul,Int.natAbs_mul] at hm0
    have hpos := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr (right_ne_zero_of_mul hx))
    have hu : IsUnit y := Zsqrtd.norm_eq_one_iff.mp (by nlinarith)
    have : Fact m.Prime := ⟨hp'⟩
    apply hh'
    rw [← GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime m,hy]
    obtain ⟨w,rfl⟩ := hu
    exact (Associated.prime (show Associated p (p*w.val) from ⟨w,rfl⟩)) hp
  have hx : F (e*f^2) ≠ 0 := by
    rw [Ne,hz]
    intro he
    apply h
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right
    exact hp.dvd_mul.mpr ((hp.dvd_mul.mp he).imp_right (fun ht => hp.dvd_of_dvd_pow ht))
  have hv : dv p (3*e*f)=false := Bool.eq_false_iff.mpr (fun ht => h ((dvIff hp.ne_zero).mp ht))
  simp only [present,hh.not_ge,hn.not_gt,or_self,ite_false,hd,hv,Bool.not_true,
    decide_eq_false sk,Bool.false_or] at hok
  obtain ⟨r,hr,he⟩ := hit hp.ne_zero L F u hz (by rw [Nat.card_eq_fintype_card,hk,hq]) hu hx _ hok
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨ht,hp⟩ := List.mem_filter.mp ht
  exact ⟨t,ht,eq_of_beq hp,he⟩
end Cb


namespace Cb
open Ideal
lemma quadrant (p : G) (h : p ≠ 0) :
    ∃ q : G, span {q} = span {p} ∧ 0 < q.re ∧ 0 ≤ q.im := by
  have aux (x : G) (hx : IsUnit x) (h1 : 0 < (p*x).re) (h2 : 0 ≤ (p*x).im) :
      ∃ q : G, span {q} = span {p} ∧ 0 < q.re ∧ 0 ≤ q.im := by
    obtain ⟨u,rfl⟩ := hx
    exact ⟨_,span_singleton_eq_span_singleton.mpr (Associated.symm ⟨u,rfl⟩),h1,h2⟩
  have h0 : p.re ≠ 0 ∨ p.im ≠ 0 := not_and_or.mp (fun hz => h (Zsqrtd.ext hz.1 hz.2))
  have hj : IsUnit J := isUnit_iff_exists_inv.mpr ⟨-J,by decide⟩
  by_cases h1 : 0 < p.re ∧ 0 ≤ p.im
  · exact ⟨_,rfl,h1⟩
  by_cases h2 : p.re < 0 ∧ p.im ≤ 0
  · exact aux (-1) isUnit_one.neg (by simp;omega) (by simp;omega)
  by_cases h3 : 0 < p.im ∧ p.re ≤ 0
  · exact aux (-J) hj.neg (by simp [J];omega) (by simp [J];omega)
  exact aux J hj (by simp [J];omega) (by simp [J];omega)

def scan (e f : G) (l : List Entry) (m : ℕ) : Bool :=
  (List.range m).all fun a => (List.range m).all fun b =>
    decide (a = 0) || present e f (7*(e*f).norm.natAbs) l ⟨a,b⟩

set_option maxHeartbeats 1000000 in
lemma cover {e f : G} (sqf : Squarefree (e*f)) (r : G)
    (hr : multiple 3 (e*f^2-r^3))
    (hr' : 0 < (e*f^2-r^3).norm.natAbs ∧ (e*f^2-r^3).norm.natAbs < 729)
    (l : List Entry) (m : ℕ) (hm : 7*(e*f).norm.natAbs < m^2)
    (test : scan e f l m)
    (killAll : ∀ (K : Type) [Field K] [NumberField K] (φ : Cb e f →+* 𝓞 K),
      Function.Injective φ → ∀ s ∈ l, cl (col φ s.1)=0) : Short e f := by
  intro K _ _ φ hd hi hs P _ hN
  rw [← cl_eq]
  by_contra h
  obtain ⟨Q,hQ,hB⟩ := least h
  obtain ⟨p,hp,he⟩ := below φ hQ
  obtain ⟨q,hq,hu,hv⟩ := quadrant p hp.ne_zero
  have hnq : q ≠ 0 := by intro hz; rw [hz] at hu;exact lt_irrefl 0 hu
  have hpr := (span_singleton_prime hnq).mp (by rw [hq];exact (span_singleton_prime hp.ne_zero).mpr hp)
  have eq := hq.trans he
  have H := avoidThree φ hi hs hd hQ q hpr eq r hr hr'
  have H' := avoidEF φ hi hs hd hQ q hpr eq sqf
  have hn : ¬ q ∣ 3*e*f := by rw [mul_assoc,hpr.dvd_mul];exact not_or.mpr ⟨H,H'⟩
  have hc : IsCoprime q (3*f) := hpr.coprime_iff_not_dvd.mpr
    (fun ht => hn (by rw [mul_right_comm];exact dvd_mul_of_dvd_left ht _))
  have hqN := (residue φ hi hs hd hQ q hpr eq).1.symm.le.trans (hB.trans hN)
  apply elimPrime φ hi hs hd hQ q hpr eq l hc (killAll K φ hi)
  apply findRoot hpr _ hqN hn
  have hS := hqN.trans_lt hm
  rw [normxy] at hS
  simp only [scan,List.all_eq_true,List.mem_range] at test
  have z := test q.re.natAbs (by nlinarith) q.im.natAbs (by nlinarith)
  have hne : q.re.natAbs ≠ 0 := by omega
  simpa [hne,Int.natCast_natAbs,abs_of_pos hu,abs_of_nonneg hv] using z

end Cb
end G19
