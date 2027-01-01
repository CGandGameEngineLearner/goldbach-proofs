import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Graphs

/-!
# From bounded remainders to a norm identity

Normalize each polynomial pair by its common divisor. Over a finite
field only finitely many bounded remainders and directions on their
prime factors occur. Matching two makes the quotient polynomial.
-/

/-! Primitive pairs and the obstruction at a ramified factor. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {u p s : R} {H V : Rad u}

def PrimitivePair (H : Rad u) : Prop := IsRelPrime H.re H.im

omit [IsDomain R] in
lemma primitive_part (hh : H ≠ 0) :
    ∃ c : R, ∃ V : Rad u, PrimitivePair V ∧ H = put u c * V := by
  have h : ∃ a b c, IsRelPrime a b ∧ c*a=H.re ∧ c*b=H.im := by
    by_cases hr : H.re = 0
    · have hi : H.im ≠ 0 := fun hz => hh (QuadraticAlgebra.ext hr hz)
      exact exists_reduced_factors' _ _ hi
    exact exists_reduced_factors _ hr _
  obtain ⟨a,b,c,hc,ha,hb⟩ := h
  refine ⟨c,⟨a,b⟩,hc,?_⟩
  apply QuadraticAlgebra.ext
  · rw [put_re]; exact ha.symm
  rw [put_im]; exact hb.symm

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma norm_put_mul (c : R) (H : Rad u) : (put u c * H).norm = c*(c*H.norm) := by
  rw [norm_pair,put_re,put_im,norm_pair]
  ring

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma PrimitivePair.right (h : PrimitivePair H) (hp : Prime p) (hd : p ∣ H.norm) :
    ¬ p ∣ H.im := by
  intro he
  have ha : p ∣ H.re^2 := by
    rw [norm_pair] at hd
    exact (dvd_sub_left (dvd_mul_of_dvd_right (dvd_pow he (by decide : 2 ≠ 0)) u)).mp hd
  exact hp.not_isUnit (h (hp.dvd_of_dvd_pow ha) he)

lemma primitive_sq (h : PrimitivePair H) (hu : Squarefree u)
    (hp : Prime p) (hs : p ∣ u) : ¬ p*p ∣ H.norm := by
  intro he
  have hd := (dvd_mul_right p p).trans he
  have hr : p ∣ H.re := by
    rw [norm_pair] at hd
    exact hp.dvd_of_dvd_pow ((dvd_sub_left (dvd_mul_of_dvd_left hs _)).mp hd)
  have hi : p*p ∣ u*H.im^2 := by
    rw [norm_pair] at he
    exact (dvd_sub_right (by rw [sq]; exact mul_dvd_mul hr hr : p*p ∣ H.re^2)).mp he
  exact h.right hp hd (hp.dvd_of_dvd_pow (hu.dvd_of_squarefree_of_mul_dvd_mul_right hi))

lemma norm_nonzero (hu : Squarefree u) (hm : ¬ IsUnit u) (H : Rad u) (hh : H ≠ 0) :
    H.norm ≠ 0 := by
  obtain ⟨p,hp,hpu⟩ := WfDvdMonoid.exists_irreducible_factor hm hu.ne_zero
  obtain ⟨c,V,hv,hc⟩ := primitive_part hh
  have hn : c ≠ 0 := by
    intro he
    rw [hc,he,map_zero,zero_mul] at hh
    contradiction
  rw [hc,norm_put_mul]
  refine mul_ne_zero hn (mul_ne_zero hn ?_)
  intro he
  apply primitive_sq hv hu hp.prime hpu
  rw [he]
  exact dvd_zero _
end PaleyWeil

end

/-! Lifting a common choice of residue directions over a factorial domain. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {u p s : R} {H V : Rad u}

lemma cancel_simple_factors {a b c : R} (hn : a ≠ 0) (h : a ∣ b*c)
    (he : ∀ p, Prime p → p ∣ a → p ∣ c → p ∣ b ∧ ¬ p*p ∣ a) :
    a ∣ b := by
  obtain ⟨A,B,S,hr,ha,hb⟩ := exists_reduced_factors a hn b
  rw [← ha,← hb] at h ⊢
  rw [← ha] at hn
  obtain ⟨hs,ht⟩ := mul_ne_zero_iff.mp hn
  rw [mul_assoc,mul_dvd_mul_iff_left hs] at h
  apply mul_dvd_mul_left
  by_contra hx
  obtain ⟨p,hp,hq⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu : IsUnit A => hx (hu.dvd)) ht
  have hd : p ∣ a := ha ▸ dvd_mul_of_dvd_right hq S
  obtain ⟨hb',hnot⟩ := he p hp.prime hd (hq.trans (hr.dvd_of_dvd_mul_left h))
  rw [← hb] at hb'
  have hi := (hp.prime.dvd_or_dvd hb').resolve_right (fun hB => hp.not_isUnit (hr hq hB))
  apply hnot
  rw [← ha]
  exact mul_dvd_mul hi hq

def wedge (H V : Rad u) := H.re*V.im - V.re*H.im

def plus (H V : Rad u) := H.re*V.im + V.re*H.im

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma wedge_mul (hd : H.norm ∣ V.norm) :
    H.norm ∣ wedge H V * plus H V := by
  rw [show wedge H V * plus H V = H.norm*V.im^2-V.norm*H.im^2 by
    rw [wedge,plus,norm_pair,norm_pair]; ring]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)

/-- Same residue directions, measured only at prime divisors of the first norm. -/
def Aligned (H V : Rad u) := ∀ p, Prime p → p ∣ H.norm → p ∣ wedge H V

lemma Aligned.full (ha : Aligned H V) (hf : PrimitivePair H) (hg : PrimitivePair V)
    (hu : Squarefree u) (ht : IsUnit (2:R)) (hn : H.norm ≠ 0) (hd : H.norm ∣ V.norm) :
    H.norm ∣ wedge H V := by
  apply cancel_simple_factors hn (wedge_mul hd)
  intro p hp hh hpv
  have hw := ha _ hp hh
  have h2 : p ∣ 2*(H.re*V.im) := by
    rw [two_mul,show H.re*V.im + H.re*V.im = wedge H V + plus H V by
      rw [wedge,plus];ring]
    exact dvd_add hw hpv
  have hr := (hp.dvd_or_dvd ((hp.dvd_or_dvd h2).resolve_left
    fun h => hp.not_isUnit (isUnit_of_dvd_unit h ht))).resolve_right
      (hg.right hp (hh.trans hd))
  have hs : p ∣ u * H.im^2 := by
    rw [norm_pair] at hh
    exact (dvd_sub_right (dvd_pow hr (by decide : 2 ≠ 0))).mp hh
  have hc := (hp.dvd_or_dvd hs).resolve_right fun h => hf.right hp hh (hp.dvd_of_dvd_pow h)
  exact ⟨hw,primitive_sq hf hu hp hc⟩
end PaleyWeil

end

/-! A quotient of primitive pairs with matching directions. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {u p s : R} {H V : Rad u}

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma star_components (H V : Rad u) :
    (star H * V).im = wedge H V ∧
    (star H * V).re * H.im = H.norm * V.im - H.re * wedge H V := by
  rw [QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,star_pair,
       QuadraticAlgebra.im_star,norm_pair,wedge]
  constructor <;> ring

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma PrimitivePair.factor (h : PrimitivePair (H*V)) : PrimitivePair V := by
  intro c hr hi
  have hh := (put_dvd.mpr ⟨hr,hi⟩ : put u c ∣ V)
  obtain ⟨ha,hb⟩ := put_dvd.mp (dvd_mul_of_dvd_right hh H)
  exact h ha hb

lemma Aligned.quotient (ha : Aligned H V) (hf : PrimitivePair H) (hg : PrimitivePair V)
    (hu : Squarefree u) (ht : IsUnit (2:R)) (hn : H.norm ≠ 0) (hd : V.norm = H.norm*s) :
    ∃ W : Rad u, PrimitivePair W ∧ W.norm = s := by
  have hh := ha.full hf hg hu ht hn ⟨s,hd⟩
  obtain ⟨hi,hr⟩ := star_components H V
  have hc : H.norm ∣ (star H * V).re := by
    apply dvd_of_dvd_mul_left_of_no_prime_factors hn
      (fun _ h1 h2 hp => hf.right hp h1 h2)
    rw [hr]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hh _)
  obtain ⟨W,hw⟩ := put_dvd.mpr (show H.norm ∣ (star H * V).re ∧ H.norm ∣ (star H * V).im from
    ⟨hc,by rwa [hi]⟩)
  have he : V = H*W := by
    apply put_cancel hn
    rw [mul_left_comm (put u H.norm) H,← hw,← mul_assoc,
        ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rw [he] at hg hd
  rw [map_mul] at hd
  exact ⟨W,hg.factor,mul_left_cancel₀ hn hd⟩
end PaleyWeil

end

/-! Two directions at each of finitely many prime factors suffice. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {u p s : R} {H V : Rad u}

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma same_direction {Z : Rad u} (hZ : PrimitivePair Z) (hp : Prime p) (hz : p ∣ Z.norm)
    (h : Z.norm ∣ H.norm) (v : Z.norm ∣ V.norm)
    (hv : p ∣ wedge Z H ↔ p ∣ wedge Z V) : p ∣ wedge H V := by
  suffices hh : p ∣ wedge H V * Z.im from
    (hp.dvd_or_dvd hh).resolve_right (hZ.right hp hz)
  by_cases hx : p ∣ wedge Z H
  · rw [show wedge H V * Z.im = H.im * wedge Z V - V.im * wedge Z H by
      simp only [wedge];ring]
    exact dvd_sub (dvd_mul_of_dvd_right (hv.mp hx) _) (dvd_mul_of_dvd_right hx _)
  have ha := (hp.dvd_or_dvd (hz.trans (wedge_mul h))).resolve_left hx
  have hb := (hp.dvd_or_dvd (hz.trans (wedge_mul v))).resolve_left (mt hv.mpr hx)
  rw [show wedge H V * Z.im = V.im * plus Z H - H.im * plus Z V by
      simp only [wedge,plus];ring]
  exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

omit [IsDomain R] in
lemma repeated_direction (F : ℕ → Rad u) (Z : Rad u)
    (hj : PrimitivePair Z) (hn : Z.norm ≠ 0) (hd : ∀ n, Z.norm ∣ (F n).norm)
    (hs : ∀ n p, Prime p → p ∣ (F n).norm → p ∣ Z.norm) :
    ∃ i j : ℕ, i < j ∧ Aligned (F i) (F j) := by
  classical
  let T := (factors Z.norm).toFinset
  let code (i : ℕ) : ↥T → Bool := fun p => decide (p.val ∣ wedge Z (F i))
  have ok (i j : ℕ) (h : code i = code j) : Aligned (F i) (F j) := by
    intro p hp hi
    have hz := hs _ _ hp hi
    apply same_direction hj hp hz (hd i) (hd j)
    obtain ⟨v,hv,he⟩ := exists_mem_factors_of_dvd hn hp.irreducible hz
    have eq := congrFun h ⟨v,Multiset.mem_toFinset.mpr hv⟩
    rw [he.dvd_iff_dvd_left,he.dvd_iff_dvd_left]
    simpa only [code,decide_eq_decide] using eq
  obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite code
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i,j,hlt,ok i j h⟩
  exact ⟨j,i,hgt,ok j i h.symm⟩
end PaleyWeil

end

/-! Removing bounded residuals by two selections over finite sets. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {u p s : R} {H V : Rad u}

omit [IsDomain R] [UniqueFactorizationMonoid R] in
lemma residue_powers (F : ℕ → Rad u) (f : ℕ → ℕ)
    (h : ∀ i j, i ≤ j → (F j).norm = (F i).norm * s^(f j - f i))
    (hs : StrictMono f) (i : ℕ) (hp : Prime p) (hd : p ∣ (F (i+1)).norm) :
    p ∣ (F 1).norm := by
  rw [h 1 _ (by omega)] at hd
  rcases hp.dvd_or_dvd hd with ha|hb
  · exact ha
  rw [h 0 1 (by decide)]
  exact dvd_mul_of_dvd_right (dvd_pow (hp.dvd_of_dvd_pow hb)
    (Nat.ne_of_gt (Nat.sub_pos_of_lt (hs (show 0 < 1 by decide))))) _

lemma powers_exact (F : ℕ → Rad u) (f : ℕ → ℕ)
    (hh : ∀ n, PrimitivePair (F n)) (hn : ∀ n, (F n).norm ≠ 0)
    (h : ∀ i j, i ≤ j → (F j).norm = (F i).norm * s^(f j - f i))
    (hs : StrictMono f) (hu : Squarefree u) (ht : IsUnit (2:R)) :
    ∃ v : ℕ, 0 < v ∧ ∃ W : Rad u, PrimitivePair W ∧ W.norm = s^v := by
  obtain ⟨i,j,hij,ha⟩ := repeated_direction (fun i => F (i+1)) (F 1)
    (hh 1) (hn 1) (fun i => ⟨_,h 1 _ (by omega)⟩)
    (fun i _ => residue_powers F f h hs i)
  have ht' : i+1 < j+1 := by omega
  exact ⟨_, Nat.sub_pos_of_lt (hs ht'),
    ha.quotient (hh _) (hh _) hu ht (hn _) (h _ _ ht'.le)⟩

lemma constant_subsequence {I : Type*} [Finite I] (f : ℕ → I) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ v, ∀ n, f (g n) = v := by
  obtain ⟨v,hv⟩ := Finite.exists_infinite_fiber f
  let Z := f ⁻¹' {v}
  have : Infinite Z := hv
  let g := Nat.Subtype.orderIsoOfNat Z
  exact ⟨fun i => (g i).val,fun _ _ hi => g.strictMono hi,v,
     fun n => (g n).property⟩

lemma from_finite {I : Type*} [Finite I] (c e : I → R)
    (h : ∀ n : ℕ, ∃ i : I, ∃ H : Rad u, PrimitivePair H ∧ H.norm ≠ 0 ∧
      c i ≠ 0 ∧ c i * H.norm = s^(2*n) * e i)
    (hu : Squarefree u) (ht : IsUnit (2:R)) :
    ∃ v : ℕ, 0 < v ∧ ∃ W : Rad u, PrimitivePair W ∧ W.norm = s^v := by
  choose f H hp hn hc he using h
  obtain ⟨g,hg,v,hv⟩ := constant_subsequence f
  have eq (n : ℕ) : c v * (H (g n)).norm = s^(2*g n)*e v := by
    simpa only [hv] using he (g n)
  have hcn : c v ≠ 0 := by simpa only [hv] using hc (g 0)
  refine powers_exact (fun n => H (g n)) (fun n => 2*g n)
    (fun n => hp _) (fun n => hn _) ?_ (fun i j hi => by dsimp; have := hg hi;omega) hu ht
  intro i j hij
  have h₁ := hg.monotone hij
  apply mul_left_cancel₀ hcn
  rw [← mul_assoc (c v),eq,eq,mul_right_comm _ (e v),← pow_add,Nat.add_sub_of_le (by omega)]
end PaleyWeil

end
