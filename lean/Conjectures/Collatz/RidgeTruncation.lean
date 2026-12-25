import Mathlib
import Conjectures.Collatz.PeakHarmonic
import Conjectures.Collatz.RidgePacking

/- Private proof candidate by Esythium, Dot-internal. Two byte-verified community
   modules supply the per-cycle drift bound and the conditional interval packing.
   This proof does not establish the hypothesized image-pair estimate. -/
namespace Esythium.RidgeTruncationResearch
open Finset

/-- Interval packing of a class of positive integers controls their capped harmonic sum. -/
theorem capped_harmonic {q V : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hV : 0 < V)
    {good : ℕ → Prop}
    (pack : ∀ a N : ℕ, 0 < N → ∀ s : Finset ℕ,
      (∀ x ∈ s, a ≤ x ∧ x < a+N ∧ good x) → (s.card:ℝ) ≤ V*(N:ℝ)^q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ s : Finset ℕ,
      (∀ x ∈ s, 0 < x ∧ good x) → (∑ x ∈ s,min t (1/(x:ℝ))) ≤ C*t^(1-q) := by
  classical
  let rho : ℝ := (2:ℝ)^(q-1)
  have hr0 : 0 < rho := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : rho < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C : ℝ := V / (1-rho)
  have Cp : 0 < C := div_pos hV (by linarith)
  have id : V+C*rho=C := by
    dsimp only [C];field_simp [ne_of_gt (show 0 < 1-rho by linarith)] ; ring
  have tail (k a : ℕ) (ha : 0 < a) (s : Finset ℕ)
      (hs : ∀ x ∈ s, a ≤ x ∧ x < 2^k*a ∧ good x) :
      (∑ x ∈ s,1/(x:ℝ)) ≤ C*(a:ℝ)^(q-1) := by
    induction k generalizing a s with
    | zero =>
      have emp : s=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro x hx; obtain ⟨hl,hh,_⟩:=hs x hx;exact not_lt_of_ge hl (by simpa using hh))
      rw [emp,sum_empty]; positivity
    | succ k ih =>
      have ar : (0:ℝ)<a := by exact_mod_cast ha
      let lo:=s.filter (fun x => x < 2*a)
      let hi:=s.filter (fun x => ¬ x < 2*a)
      have lpack : (lo.card:ℝ) ≤ V*(a:ℝ)^q := by
        apply pack a a ha
        intro x hx;obtain ⟨hsx,hh⟩ := mem_filter.mp hx
        exact ⟨(hs x hsx).1,by omega,(hs x hsx).2.2⟩
      have lb : (∑ x ∈ lo,1/(x:ℝ)) ≤ V*(a:ℝ)^(q-1) := by
        calc
          _ ≤ ∑ _x ∈ lo,1/(a:ℝ) := by
            apply sum_le_sum;intro x hx
            have sub : a ≤ x := (hs x (mem_filter.mp hx).1).1
            exact one_div_le_one_div_of_le ar (by exact_mod_cast sub)
          _ = (lo.card:ℝ)*(1/(a:ℝ)) := by simp
          _ ≤ (V*(a:ℝ)^q)*(1/(a:ℝ)) := mul_le_mul_of_nonneg_right lpack (by positivity)
          _ = _ := by rw [Real.rpow_sub ar,Real.rpow_one];ring
      have hb : (∑ x ∈ hi,1/(x:ℝ)) ≤ C*((2*a:ℕ):ℝ)^(q-1) := by
        apply ih (2*a) (by omega) hi
        intro x hx;obtain ⟨hsx,hh⟩:=mem_filter.mp hx
        have up: 2^(k+1)*a = 2^k*(2*a) := by rw [pow_succ];ring
        exact ⟨by omega,up ▸ (hs x hsx).2.1,(hs x hsx).2.2⟩
      have combine := add_le_add lb hb
      rw [←sum_filter_add_sum_filter_not s (fun x => x < 2*a)]
      calc
        _ ≤ V*(a:ℝ)^(q-1) + C*((2*a:ℕ):ℝ)^(q-1) := combine
        _ = (V+C*rho)*(a:ℝ)^(q-1) := by
          push_cast;rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) ar.le];dsimp only [rho];ring
        _ = _ := by rw [id]
  have tail' (a : ℕ) (ha : 0 < a) (s : Finset ℕ) (hs : ∀ x ∈ s,a ≤ x ∧ good x) :
      (∑ x ∈ s,1/(x:ℝ)) ≤ C*(a:ℝ)^(q-1) := by
    let k:=s.sup (fun x=>x)
    apply tail k a ha s
    intro x hx
    have xle : x≤k := le_sup (f:=fun z=>z) hx
    have klt := @Nat.lt_two_pow_self k
    have up : 2^k ≤ (2:ℕ)^k*a := Nat.le_mul_of_pos_right _ ha
    exact ⟨(hs x hx).1,by omega,(hs x hx).2⟩
  refine ⟨V*(2:ℝ)^q+C,by positivity,?_⟩
  intro t ht s hs
  have cap_le (z : Finset ℕ) : (∑ x ∈ z,min t (1/(x:ℝ))) ≤ ∑ x ∈ z,1/(x:ℝ) :=
    sum_le_sum (fun _ _ => min_le_right _ _)
  by_cases large : 1 ≤ t
  · have hh := tail' 1 (by decide) s (fun x hx => ⟨(hs x hx).1,(hs x hx).2⟩)
    simp only [Nat.cast_one,Real.one_rpow,mul_one] at hh
    have tpow : 1 ≤ t^(1-q) := Real.one_le_rpow large (by linarith)
    calc
      _ ≤ C := (cap_le s).trans hh
      _ ≤ V*(2:ℝ)^q+C := le_add_of_nonneg_left (by positivity)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left tpow (show 0 ≤ V*(2:ℝ)^q+C by positivity)
  · let a : ℕ := ⌈t⁻¹⌉₊
    have ha : 0 < a := Nat.ceil_pos.mpr (inv_pos.mpr ht)
    have ar : (0:ℝ)<a := by exact_mod_cast ha
    have a1 : t⁻¹ ≤ (a:ℝ) := Nat.le_ceil _
    have a2 : (a:ℝ) ≤ 2*t⁻¹ := by
      have hh:=Nat.ceil_lt_add_one (inv_nonneg.mpr ht.le)
      have tr : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr (by linarith)
      dsimp only [a];linarith
    let lo:=s.filter (fun x => x<a)
    let hi:=s.filter (fun x => ¬ x<a)
    have lp : (lo.card:ℝ) ≤ V*(a:ℝ)^q := by
      apply pack 0 a ha
      intro x hx;obtain ⟨xx,xy⟩:=mem_filter.mp hx
      exact ⟨by omega,by omega,(hs x xx).2⟩
    have lb : (∑ x ∈ lo,min t (1/(x:ℝ))) ≤ V*(2:ℝ)^q*t^(1-q) := by
      calc
        _ ≤ ∑ _x ∈ lo,t := sum_le_sum (fun _ _ => min_le_left _ _)
        _ = (lo.card:ℝ)*t := by simp
        _ ≤ (V*(a:ℝ)^q)*t := mul_le_mul_of_nonneg_right lp ht.le
        _ ≤ (V*(2*t⁻¹)^q)*t := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ar.le a2 hq0) hV.le) ht.le
        _ = _ := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (inv_nonneg.mpr ht.le),Real.inv_rpow ht.le,
            Real.rpow_sub ht,Real.rpow_one];ring
    have hb : (∑ x ∈ hi,min t (1/(x:ℝ))) ≤ C*t^(1-q) := by
      have tailbound := tail' a ha hi (by
        intro x hx;obtain ⟨xx,xy⟩ := mem_filter.mp hx
        exact ⟨by omega,(hs x xx).2⟩)
      have aa : (a:ℝ)^(q-1) ≤ (t⁻¹)^(q-1) := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ht) a1 (by linarith)
      have eq : (t⁻¹)^(q-1)=t^(1-q) := by
        rw [Real.inv_rpow ht.le,←Real.rpow_neg ht.le];congr 1;ring
      exact (cap_le hi).trans (tailbound.trans (mul_le_mul_of_nonneg_left (eq ▸ aa) Cp.le))
    rw [←sum_filter_add_sum_filter_not s (fun x=>x<a)]
    calc
      _ ≤ V*(2:ℝ)^q*t^(1-q)+C*t^(1-q) := add_le_add lb hb
      _ = _ := by ring

end Esythium.RidgeTruncationResearch

namespace Esythium.RidgeTruncationResearch
open Finset Function

def T (x : ℕ) := if x % 2=0 then x/2 else (3*x+1)/2
def X (n x : ℕ) := Nat.rec (motive:=fun _=>ℕ) x (fun _ y=>T y) n
def O (n x : ℕ) := (range n).filter (fun i=>X i x % 2 = 1)
def W (n x : ℕ) := (O n x).card
noncomputable def drift (z : ℕ×ℕ) := (z.2:ℝ)-(Real.log 3/Real.log 2)*(W z.2 z.1:ℝ)
def primitive (x A : ℕ) : Prop := 0 < x ∧ 0 < A ∧ X A x=x ∧ ∀ j, 0 < j → j < A → X j x≠x
def bottom (z : ℕ×ℕ) : Prop := primitive z.1 z.2 ∧ ∀ i < z.2, z.1  ≤  X i z.1
def states (z : ℕ×ℕ) := (range z.2).image (fun i=>X i z.1)
def periodic (x : ℕ) : Prop := 0 < x ∧ ∃ A,0 < A ∧ X A x=x

lemma addX (a b x : ℕ) : X (a+b) x = X b (X a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg T ih
lemma positiveX (n x : ℕ) (hx : 0 < x) : 0 < X n x := by
  induction n with
  | zero => exact hx
  | succ n ih => change 0 < T (X n x);unfold T;split <;> omega
lemma samePeriod {A x : ℕ} (he : X A x=x) (i : ℕ) : X A (X i x)=X i x := by
  calc _ = X (i+A) x := (addX ..).symm
       _ = X (A+i) x := by rw [Nat.add_comm]
       _ = X i x := by rw [addX,he]
lemma genuine {z x} (hz : bottom z) (hx : x∈states z) : periodic x := by
  obtain ⟨i,_,rfl⟩:=mem_image.mp hx
  exact ⟨positiveX _ _ hz.1.1, z.2, hz.1.2.1,samePeriod hz.1.2.2.1 _⟩
lemma minAll {z} (hz : bottom z) (i : ℕ) : z.1  ≤  X i z.1 := by
  have hp:=hz.1.2.1
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < z.2
    · exact hz.2 n h
    · have eq : n=z.2+(n-z.2) := by omega
      conv_rhs => rw [eq,addX,hz.1.2.2.1]
      exact ih (n-z.2) (by omega)
lemma rangeInj {z} (hz : bottom z) :
    Set.InjOn (fun i=>X i z.1) (range z.2) := by
  intro i hi j hj eq
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have bad (u v : ℕ) (hu : u < z.2) (hv : v < z.2) (hlt : u < v) (he : X u z.1=X v z.1) : False := by
    have hh := congrArg (X (z.2-u)) he
    rw [←addX,←addX,show u+(z.2-u)=z.2 by omega,hz.1.2.2.1] at hh
    rw [show v+(z.2-u)=z.2+(v-u) by omega,addX,hz.1.2.2.1] at hh
    exact hz.1.2.2.2 _ (by omega) (by omega) hh.symm
  by_contra! hn
  rcases lt_or_gt_of_ne hn with he|he
  · exact bad _ _ hi' hj' he eq
  · exact bad _ _ hj' hi' he eq.symm
lemma stateDisjoint {z v : ℕ×ℕ} (hz : bottom z) (hv : bottom v) (hne : z≠v) :
    Disjoint (states z) (states v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hix⟩:=mem_image.mp hx
  obtain ⟨j,hj,hjx⟩:=mem_image.mp hy
  have hi':=mem_range.mp hi
  have hj':=mem_range.mp hj
  have less (a b : ℕ×ℕ) (ha : bottom a) (hb : bottom b) (i j : ℕ)
      (hi : i < a.2) (he : X i a.1=X j b.1) : b.1 ≤ a.1 := by
    have hh := congrArg (X (a.2-i)) he
    rw [←addX,←addX,show i+(a.2-i)=a.2 by omega,ha.1.2.2.1] at hh
    exact hh ▸ minAll hb _
  have eq0 : z.1=v.1 := le_antisymm
    (less v z hv hz j i hj' (hjx.trans hix.symm)) (less z v hz hv i j hi' (hix.trans hjx.symm))
  have a:=hz.1.2.2.1
  have b:=hv.1.2.2.1
  have eq1 : z.2=v.2 := by
    by_contra! hh;rcases lt_or_gt_of_ne hh with hl|hl
    · exact hv.1.2.2.2 _ hz.1.2.1 hl (eq0 ▸ a)
    · exact hz.1.2.2.2 _ hv.1.2.1 hl (eq0.symm ▸ b)
  exact hne (Prod.ext eq0 eq1)

lemma cap_sum_min (t : ℝ) (ht : 0  ≤  t) (s : Finset ℕ) (f : ℕ→ℝ) (hf:∀ i∈s,0 ≤ f i) :
    min t (∑ i∈s,f i)  ≤  ∑ i∈s,min t (f i) := by
  by_cases all : ∀ i∈s,f i  ≤  t
  · calc
      _  ≤  ∑ i∈s,f i := min_le_right _ _
      _ = _ := sum_congr rfl (fun i hi => (min_eq_right (all i hi)).symm)
  · push Not at all
    obtain ⟨i,hi,ht'⟩ := all
    calc
      _  ≤  t := min_le_left _ _
      _ = min t (f i) := (min_eq_left ht'.le).symm
      _  ≤  _ := single_le_sum (fun j hj=>le_min ht (hf j hj)) hi

lemma cap_cycle (t : ℝ) (ht : 0  ≤  t) {z : ℕ×ℕ} (hz : bottom z) :
    min t (drift z)  ≤  ∑ x ∈ states z, min t (1/(x:ℝ)) := by
  have harmonic := Conjectures.Collatz.PeakHarmonic z.1 z.2 hz.1.1 hz.1.2.1 hz.1.2.2.1
  let R := ∑ i∈O z.2 z.1, 1/(X i z.1:ℝ)
  change 0 < drift z ∧ R/4  ≤  drift z * Real.log 2 ∧ drift z * Real.log 2  ≤  R/3 at harmonic
  have rn : 0  ≤  R := by dsimp only [R];positivity
  have ln : (1:ℝ)/2  ≤  Real.log 2 := by
    have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh ⊢;exact hh
  have le : drift z  ≤  R := by
    have mul:=mul_le_mul_of_nonneg_left ln harmonic.1.le
    linarith only [harmonic.2.2,mul,rn]
  have total : R  ≤  ∑ i∈range z.2,1/(X i z.1:ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)
  calc
    min t (drift z)  ≤  min t (∑ i∈range z.2,1/(X i z.1:ℝ)) := min_le_min_left _ (le.trans total)
    _  ≤  ∑ i∈range z.2,min t (1/(X i z.1:ℝ)) := cap_sum_min _ ht _ _ (by intros;positivity)
    _ = _ := (sum_image (f:=fun x:ℕ=>min t (1/(x:ℝ))) (rangeInj hz)).symm

end Esythium.RidgeTruncationResearch

open Esythium.RidgeTruncationResearch Finset in
theorem Conjectures.Collatz.RidgeTruncation : by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let Btm : ℕ → ℕ → Prop := fun x A => C x A ∧ ∀ i < A, x ≤ X i x; let Cy : ℕ × ℕ → Prop := fun z => Btm z.1 z.2; let K : ℕ × ℕ → ℕ := fun z => W z.2 z.1; let d : ℕ × ℕ → ℝ := fun z => D z.2 z.1; let g : ℕ × ℕ → ℕ := fun z => Nat.gcd z.2 (K z); let q : ℝ := 46583 / 50000; let H : Prop := ∃ U : ℝ, 0 < U ∧ ∀ u Y t : ℕ, 2 ≤ Y → (241 / 20 : ℝ) * (Real.log (2 * (Y : ℝ)) / Real.log 2) ≤ (t : ℝ) → (((Finset.Ico u (u + Y)).image (fun z => (X t z, W t z))).card : ℝ) ≤ U * (Y : ℝ) ^ q; H → ∃ V : ℝ, 0 < V ∧ ∀ t : ℝ, 0 < t → ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, Cy z) → (∑ z ∈ S, min t (d z)) ≤ V * t ^ (1 - q)) := by
  intro T₀ X₀ O₀ W₀ C₀ a₀ D₀ Btm₀ Cy₀ K₀ d₀ g₀ q H hyp
  obtain ⟨V,vp,pack⟩ := Conjectures.Collatz.RidgePacking hyp
  have pck : ∀ a N : ℕ, 0 < N → ∀ s : Finset ℕ, (∀ x ∈ s,a ≤ x ∧ x < a + N ∧ periodic x) →
      (s.card:ℝ) ≤ V*(N:ℝ)^q := pack
  obtain ⟨C,hC,cap⟩:=capped_harmonic (q:=q) (V:=V) (good:=periodic)
    (by norm_num [q]) (by norm_num [q]) vp pck
  refine ⟨C,hC,?_⟩
  intro t ht S hh
  change (∀ z∈S,bottom z) at hh
  change (∑ z∈S,min t (drift z)) ≤ C*t^(1-q)
  have dis : (↑S : Set (ℕ×ℕ)).PairwiseDisjoint states := by
    intro i hi j hj ne;exact stateDisjoint (hh i hi) (hh j hj) ne
  calc
    _ ≤ ∑ z∈S,∑ x∈states z,min t (1/(x:ℝ)) := sum_le_sum (fun z hz=>cap_cycle t ht.le (hh z hz))
    _ = ∑ x∈S.biUnion states,min t (1/(x:ℝ)) := (sum_biUnion dis).symm
    _ ≤ _ := cap t ht _ (by
      intro x hx
      obtain ⟨z,hz,hx⟩:=mem_biUnion.mp hx
      have hp:=genuine (hh z hz) hx
      exact ⟨hp.1,hp⟩)
