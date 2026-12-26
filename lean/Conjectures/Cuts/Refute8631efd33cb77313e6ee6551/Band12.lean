import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band12A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section CutoffCarrier. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffMenu FiveCycle.CutoffFiber FiveCycle.CutoffMass
open FiveCycle.PrimeInput FiveCycle.PrimeProduct FiveCycle.PrimeCharge FiveCycle.MasterCrt

namespace FiveCycle.CutoffCarrier

variable {J Z j D A X T B H : ℕ} {s : Menu J} {ε Y : ℝ} {u : Supply X T Z X}

set_option maxHeartbeats 850000 in
theorem tot {F : Finset ℕ} (h : Primes F) :
    modulus F ≤ 2^F.card * (modulus F).totient := by
  induction F using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p F hpf ih =>
    have hp := h _ (Finset.mem_insert_self _ _)
    have hF : Primes F := fun _ hq => h _ (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (modulus F) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hF q hq)).mpr (by rintro rfl; exact hpf hq)
    have he : modulus (insert p F) = p * modulus F := Finset.prod_insert hpf
    rw [he,Finset.card_insert_of_notMem hpf,pow_succ',Nat.totient_mul hc,mul_mul_mul_comm]
    exact Nat.mul_le_mul (PrimeTotient.power hp.isPrimePow) (ih hF)

set_option maxHeartbeats 850000 in
def prod (Z X i : ℕ) := modulus (large Z X i)

set_option maxHeartbeats 850000 in
theorem width (h : Window u B H) (hd : H < Z^(D+1)) {i} (hi : i ∈ u.I) :
    (large Z X i).card ≤ D := by
  have hz : 1 ≤ Z := (by decide : 1 ≤ 3).trans (u.ht.trans u.hz)
  have he : Z^(large Z X i).card ≤ prod Z X i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun r hr => (mem_high.mp (Finset.mem_inter.mp hr).2).2.1.le
  by_contra! h'
  exact (not_le.mpr hd) ((Nat.pow_le_pow_right hz h').trans (he.trans (cap h hi)))

set_option maxHeartbeats 850000 in
theorem fibre (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) {I : Finset ℕ} (hi : I ⊆ u.I)
    (v : ℕ) (hv : v ∈ I.image (prod Z X)) :
    ((I.filter fun i => prod Z X i = v).card:ℝ) ≤
      (fee X Y * (2:ℝ)^D) * (1/v) := by
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hv
  let m := prod Z X i
  have hm : 0 < m := PrimeProduct.pos Z X i
  have ht := Nat.totient_pos.mpr hm
  have hu : Y ≤ (X:ℝ)/m := hx.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (Nat.cast_le.mpr (cap h (hi hi'))))
  refine le_trans (single (m-1) hm hy hu ?_) ?_
  · intro l hl
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hl
    have hh := (u.interval _ (hi hl)).1
    refine ⟨u.prime _ (hi hl),by omega,Nat.ModEq.add_right_cancel' 1 ?_⟩
    have hm' : m ∣ l+1 := by
      rw [show m = prod Z X l from he.symm]
      exact (dvd_mul_left _ _).trans (PrimeProduct.divides T Z X l)
    rw [Nat.sub_add_cancel hm]
    exact (Nat.modEq_zero_iff_dvd.mpr hm').trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  have hpr : Primes (large Z X i) := fun _ hr => (mem_high.mp (Finset.mem_inter.mp hr).2).1
  have he : (m:ℝ) ≤ (2:ℝ)^D * m.totient := by
    exact_mod_cast (tot hpr).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (width h hd (hi hi'))))
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  change fee X Y / (m.totient:ℝ) ≤ (fee X Y * (2:ℝ)^D) * (1/m)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left he hf

set_option maxHeartbeats 850000 in
noncomputable def feeAll (X D Z j : ℕ) (Y ε : ℝ) :=
  (fee X Y * (2:ℝ)^D) * (ε * (1 + j * (3528 / Real.log Z))^D)

set_option maxHeartbeats 850000 in
theorem loss (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) (hl : s.L^2 ≤ Z) (hj : X ≤ Z*2^j)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε) :
    ((u.I.filter fun i => fails s A (large Z X i)).card:ℝ) ≤ feeAll X D Z j Y ε := by
  let I := u.I.filter fun i => fails s A (large Z X i)
  have hi : I ⊆ u.I := Finset.filter_subset _ _
  have hz := (by decide : 1 < 3).trans_le (u.ht.trans u.hz)
  have hp (r) (hr : r ∈ high Z X) : r.Prime ∧ Z < r ∧ r ≤ Z*2^j := by
    obtain ⟨ha,hb,hc⟩ := mem_high.mp hr
    exact ⟨ha,hb,hc.trans hj⟩
  have he (i) (hh : i ∈ I) : prod Z X i ∈ I.image (prod Z X) := Finset.mem_image_of_mem _ hh
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  rw [Finset.card_eq_sum_card_fiberwise he,Nat.cast_sum,feeAll]
  refine (Finset.sum_le_sum (fibre h hd hy hx hi)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (CutoffMass.bound hz hl j hp hs ?_) (by positivity)
  intro v hv
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hv
  exact ⟨large Z X i,Finset.inter_subset_right,width h hd (hi hi'),rfl,
    (Finset.mem_filter.mp hi').2⟩

end FiveCycle.CutoffCarrier
end

/- Upstream section CutoffGood. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffMenu FiveCycle.CutoffFiber FiveCycle.CutoffMass FiveCycle.CutoffCarrier
open FiveCycle.PrimeInput FiveCycle.PrimeProduct FiveCycle.MasterCrt

namespace FiveCycle.CutoffGood

variable {J Z j D A X T B H N : ℕ} {s : Menu J} {ε Y : ℝ} {u : Supply X T Z X}

set_option maxHeartbeats 850000 in
def good (s : Menu J) (A Z X : ℕ) (k : Fin J) (i : ℕ) : Prop :=
  (∏ r ∈ large Z X i, Nat.gcd (r-1) (s.E k))^A ≤ 2^(s.n k)

set_option maxHeartbeats 850000 in
theorem best (I : Finset ℕ) (hJ : 0 < J)
    (hc : (I.filter fun i => fails s A (large Z X i)).card + J*N ≤ I.card) :
    ∃ k : Fin J, N ≤ (I.filter (good s A Z X k)).card := by
  let G (k : Fin J) := I.filter (good s A Z X k)
  let F := I.filter fun i => fails s A (large Z X i)
  have he : I ⊆ F ∪ Finset.univ.biUnion G := by
    intro i hi
    by_cases h : fails s A (large Z X i)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    unfold fails at h
    push Not at h
    obtain ⟨k,hk⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,hk⟩⟩)
  have hn : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0,hJ⟩,Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => (G j).card) hn
  have hh : J*N ≤ J*(G k).card := by
    refine Nat.le_of_add_le_add_left (hc.trans ((Finset.card_le_card he).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))))
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hk).trans_eq ?_)
    simp
  exact ⟨k,Nat.le_of_mul_le_mul_left hh hJ⟩

set_option maxHeartbeats 850000 in
theorem select (h : Window u B H) (hd : H < Z^(D+1)) (hy : 1 < Y)
    (hx : Y ≤ (X:ℝ)/H) (hl : s.L^2 ≤ Z) (hj : X ≤ Z*2^j)
    (hs : ((exceptional s A D).card:ℝ) ≤ Fintype.card (Grid D s.L) * ε)
    (hJ : 0 < J) (hN : 0 < N)
    (hc : feeAll X D Z j Y ε + (J:ℝ)*N ≤ u.I.card) :
    ∃ (k : Fin J) (v : Supply X T Z X), v.I ⊆ u.I ∧ N ≤ v.I.card ∧
      Window v B H ∧ ∀ i ∈ v.I, good s A Z X k i := by
  have he := (add_le_add (loss h hd hy hx hl hj hs) le_rfl).trans hc
  obtain ⟨k,hk⟩ := best (s := s) (Z := Z) (X := X) (A := A) (N := N) u.I hJ
    (by exact_mod_cast he)
  let W := u.I.filter (good s A Z X k)
  have hw : W ⊆ u.I := Finset.filter_subset _ _
  have hn : W.Nonempty := Finset.card_pos.mp (hN.trans_le hk)
  have ht (i) (hi : i ∈ W) : modulus (large Z X i) ≤ X :=
    (Nat.le_of_dvd (Nat.succ_pos i) ((dvd_mul_left _ _).trans
      (PrimeProduct.divides T Z X i))).trans (u.interval i (hw hi)).1
  exact ⟨k,restrict u hw hn ht,hw,hk,
    ⟨fun i hi => h.single i (hw hi),fun i hi => h.joint i (hw hi)⟩,
    fun _ hi => (Finset.mem_filter.mp hi).2⟩

end FiveCycle.CutoffGood
end

/- Upstream section CutoffOrder. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffMenu FiveCycle.PrimeInput FiveCycle.CutoffGood

namespace FiveCycle.CutoffOrder

variable {J Z X A r i : ℕ} {s : Menu J} {k : Fin J}

set_option maxHeartbeats 650000 in
theorem point (h : good s A Z X k i) (hr : r ∈ large Z X i) :
    (Nat.gcd (r-1) (s.E k))^A ≤ 2^(s.n k) := by
  have he := Nat.pos_of_dvd_of_pos (s.dvd k) (NeZero.pos s.L)
  have hp : 0 < ∏ q ∈ large Z X i, Nat.gcd (q-1) (s.E k) :=
    Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_right _ he
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hp
    (Finset.dvd_prod_of_mem (fun q => Nat.gcd (q-1) (s.E k)) hr)) A).trans h

set_option maxHeartbeats 650000 in
theorem two (ha : 2 ≤ A) (h : Nat.gcd (r-1) (s.E k)^A ≤ 2^(s.n k)) :
    2^(r-1).factorization 2 ∣ s.E k := by
  have hn := s.pos k
  have ht := s.small k (2^(s.n k)) (by positivity) le_rfl
  by_cases hh : (r-1).factorization 2 ≤ s.n k
  · exact (pow_dvd_pow _ hh).trans ht
  have hd := (pow_dvd_pow 2 (le_of_not_ge hh)).trans (Nat.ordProj_dvd (r-1) 2)
  have hp : 0 < Nat.gcd (r-1) (s.E k) := Nat.gcd_pos_of_pos_right _
    (Nat.pos_of_dvd_of_pos (s.dvd k) (NeZero.pos s.L))
  have hl := (Nat.pow_le_pow_left (Nat.le_of_dvd hp (Nat.dvd_gcd hd ht)) A).trans h
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hl
  have := Nat.mul_le_mul_left (s.n k) ha
  omega

set_option maxHeartbeats 650000 in
theorem cap (ha : 2 ≤ A) (h : Nat.gcd (r-1) (s.E k)^A ≤ 2^(s.n k)) :
    Nat.gcd (r-1) (s.E k) ≤ 2^(s.n k / A + 1) := by
  apply le_of_not_gt
  intro hh
  have hu := (Nat.pow_lt_pow_left hh (by omega : A ≠ 0)).trans_le h
  rw [← pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hu
  exact (not_le.mpr hu) (by
    rw [add_mul,one_mul,mul_comm (s.n k / A)]
    have := Nat.div_add_mod (s.n k) A
    have := Nat.mod_lt (s.n k) (by omega : 0 < A)
    omega)

end FiveCycle.CutoffOrder
end

/- Upstream section PrimeStratum. -/
section
open scoped BigOperators Classical

namespace FiveCycle.PrimeStratum

theorem select {I : Finset ℕ} (f : ℕ → ℕ) {B n R : ℕ} (hi : I.Nonempty) (hb : 1 < B)
    (hr : R < B^n) (hf : ∀ i ∈ I, 1 ≤ f i ∧ f i ≤ R) :
    ∃ U ⊆ I, U.Nonempty ∧ I.card ≤ n*U.card ∧
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ ∀ i ∈ U, f i ≤ r ∧ r ≤ B*f i := by
  let A := Finset.range n
  let g (i : ℕ) := Nat.log B (f i)
  have hMaps (i : ℕ) (hiI : i ∈ I) : g i ∈ A :=
    Finset.mem_range.mpr ((Nat.log_lt_iff_lt_pow hb (Nat.ne_of_gt (hf i hiI).1)).mpr
      ((hf i hiI).2.trans_lt hr))
  obtain ⟨i₀,hi₀⟩ := hi
  have hA : A.Nonempty := ⟨g i₀, hMaps i₀ hi₀⟩
  let fibre (j : ℕ) := I.filter fun i => g i = j
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image A (fun j => (fibre j).card) hA
  let U := fibre j
  have hSub : U ⊆ I := Finset.filter_subset _ _
  have hSum : (∑ k ∈ A, (fibre k).card) = I.card := by
    simpa [fibre] using
      Finset.sum_fiberwise_of_maps_to hMaps (fun _ => (1 : ℕ))
  have hCard : I.card ≤ n*U.card := by
    calc
      _ = ∑ k ∈ A, (fibre k).card := hSum.symm
      _ ≤ ∑ _k ∈ A, U.card := Finset.sum_le_sum hj
      _ = _ := by simp [A]
  have hUne : U.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, mul_zero] at hCard
    exact (not_le_of_gt (Finset.card_pos.mpr ⟨i₀,hi₀⟩)) hCard
  let r := min R (B^(j+1))
  have hR : 1 ≤ R := (hf i₀ hi₀).1.trans (hf i₀ hi₀).2
  have hBpow : 1 ≤ B^(j+1) := pow_pos (by omega : 0 < B) _
  refine ⟨U,hSub,hUne,hCard,r,le_min hR hBpow,min_le_left _ _,?_⟩
  intro i hiU
  obtain ⟨hiI,he⟩ := Finset.mem_filter.mp hiU
  change Nat.log B (f i) = j at he
  have hl := Nat.pow_log_le_self B (Nat.ne_of_gt (hf i hiI).1)
  have hu := Nat.lt_pow_succ_log_self hb (f i)
  rw [he] at hl hu
  refine ⟨le_min (hf i hiI).2 hu.le, (min_le_right _ _).trans ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ hl

end FiveCycle.PrimeStratum
end

/- Upstream section PrimePhase. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PrimeInput FiveCycle.PrimeDraw FiveCycle.PrimeProduct

namespace FiveCycle.PrimePhase

variable {X T Z A H B W k R n : ℕ} {u : Supply X T Z X}

set_option maxHeartbeats 650000 in
noncomputable def marginalRate (A B H W R : ℕ) :=
  max (1/(W * (A:ℝ))) ((R:ℝ)/(W*B*(H:ℝ)))

set_option maxHeartbeats 650000 in
structure Block (u : Supply X T Z X) (A B H W n : ℕ) where
  R : ℕ
  old : Supply X T Z R
  sub : old.I ⊆ u.I
  size : u.I.card ≤ n*old.I.card
  hp : 0 < R
  cap : R ≤ H
  top : ∀ i ∈ old.I, modulus (large Z R i) ≤ R
  v : Marginal old
  eq : v.ρ = marginalRate A B H W R
  spread : ∀ i ∈ old.I, 2^(plus Z i ∪ minus Z i).card ≤ W

set_option maxHeartbeats 650000 in
theorem lower (h : Window u A H) (ha : 0 < A) (hh : 0 < H) (hb : 1 < B)
    (hw : 0 < W) {i : ℕ} (hi : i ∈ u.I) (hr : R ≤ B * modulus (large Z X i)) :
    marginalRate A B H W R * W * modulus (medium T Z i) ≤ (T:ℝ)^(medium T Z i).card := by
  have hl : (modulus (medium T Z i):ℝ) ≤ A * (T:ℝ)^(medium T Z i).card := by
    exact_mod_cast h.single i hi
  have hj : (R:ℝ) * modulus (medium T Z i) ≤
      B * (H * (T:ℝ)^(medium T Z i).card) := by
    have hu := (Nat.mul_le_mul_right (modulus (medium T Z i)) hr)
    rw [mul_assoc,mul_comm (modulus (large Z X i))] at hu
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ (h.joint i hi))
  have hb' : 0 < B := by omega
  rw [marginalRate,max_mul_of_nonneg _ _ (Nat.cast_nonneg _),
    max_mul_of_nonneg _ _ (Nat.cast_nonneg _),max_le_iff]
  constructor
  · field_simp
    linarith only [hl]
  · field_simp
    linarith only [hj]

set_option maxHeartbeats 650000 in
theorem select (h : Window u A H) (ha : 0 < A) (hh : 0 < H) (hx : H ≤ X)
    (hb : 1 < B) (hn : H < B^n) (hk : 0 < k) (hw : 0 < W)
    (hs : (2^k)^(2^k)*X^2 ≤ W^k) :
    Nonempty (Block u A B H W n) := by
  obtain ⟨U,hU,hu,hsize,r,hr,hup,ht⟩ := PrimeStratum.select
    (fun i => modulus (large Z X i)) u.nonempty hb hn
    (fun i hi => ⟨PrimeProduct.pos _ _ _,PrimeProduct.cap h hi⟩)
  let g := PrimeProduct.restrict u hU hu (R := r) (fun i hi => (ht i hi).1)
  have hp : 0 < marginalRate A B H W r :=
    lt_of_lt_of_le (by positivity : 0 < (1:ℝ)/(W*(A:ℝ))) (le_max_left _ _)
  let v := PrimeSpread.marginal g hk hs hp
    (fun i hi => lower h ha hh hb hw (hU hi) (ht i hi).2)
  exact ⟨⟨r,g,hU,hsize,hr,hup,fun i hi => (PrimeProduct.sub (hup.trans hx) Z i).trans
    (ht i hi).1,v,rfl,fun _ hi => PrimeSpread.width g hk hs hi⟩⟩

end FiveCycle.PrimePhase
end

/- Upstream section PrimeStage. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimePhase FiveCycle.PrimeInput FiveCycle.PrimeConfig

namespace FiveCycle.PrimeStage

variable {X T Z A B H W n : ℕ} {u : Supply X T Z X}

set_option maxHeartbeats 850000 in
structure Scalars (X T Z A B H W : ℕ) where
  N : ℕ
  D : ℕ
  a : ℝ
  h : ℝ
  target : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  C : ℝ
  V : ℕ
  G : ℝ
  t : ℕ
  J : ℕ
  j : ℕ
  L : ℕ
  Q : ℕ
  Y : ℝ
  hN : 0 < N
  hA : 0 < A
  hB : 1 < B
  hH : 0 < H
  hW : 0 < W
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < target
  hX : H ≤ X
  hzX : Z ≤ X
  hD : H < Z^(D+1)
  hJ : X ≤ T^(2^J)
  hj : X ≤ Z*2^j
  hL : 0 < L
  hLT : L ≤ T
  hQ : 0 < Q
  hZ : Q^2 ≤ Z
  hY : 1 < Y
  space : Y ≤ (X:ℝ)/(L*H)
  pop : 93 * Real.log X ≤ 100 * Real.log ((N:ℝ)*(1/((W:ℝ)*A))/8)
  small : 2*(a*(2*G+1)) ≤ (Z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ Z
  product : 16*target*((W:ℝ)*B*H) ≤ (N:ℝ)
  hC : 0 < C
  ht : 0 < t
  fixed : 8*(t:ℝ)*((W:ℝ)*B*H) ≤ (N:ℝ)
  energy : PrimePair.upper X D Z Q j N (1/((W:ℝ)*A)) ((W:ℝ)/L) Y ≤ (C/16)*(N:ℝ)^2
  overlap : W*B*(H:ℝ) + (2:ℝ)^D * X * (1 + Real.log L + (W:ℝ)/L) ≤
    (G/64)*(N:ℝ)
  large_fee : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ target/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h target G D ≤
    (target/8)*((degree:ℝ)+1)

variable (d : Scalars X T Z A B H W) (b : Block u A B H W n)

set_option maxHeartbeats 850000 in
private theorem rise {n m c a t : ℝ} (hn : 0 < n) (hm : n ≤ m)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (h : n*a+t ≤ c*n^2) :
    m*a+t ≤ c*m^2 := by
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ m*(n*a+t) := by nlinarith only [mul_le_mul_of_nonneg_right hm ht]
    _ ≤ m*(c*n^2) := mul_le_mul_of_nonneg_left h (hn.le.trans hm)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hm
        (mul_nonneg (mul_nonneg hc hn.le) (hn.le.trans hm))
      nlinarith only [hh]

set_option maxHeartbeats 850000 in
theorem low : 1/((W:ℝ)*A) ≤ b.v.ρ := by
  rw [b.eq]
  exact le_max_left _ _

set_option maxHeartbeats 850000 in
theorem quota (d : Scalars X T Z A B H W) :
    (b.R:ℝ)/b.v.ρ ≤ (W:ℝ)*B*H := by
  have hw := d.hW
  have hh := d.hH
  have hb : 0 < B := by have := d.hB; omega
  rw [div_le_iff₀ b.v.pos,mul_comm,← div_le_iff₀ (by positivity),b.eq]
  exact le_max_right _ _

set_option maxHeartbeats 850000 in
theorem energy (hn : d.N ≤ b.old.I.card) :
    PrimePair.upper X d.D Z d.Q d.j b.old.I.card b.v.ρ ((W:ℝ)/d.L) d.Y ≤
      d.C/16 * (b.old.I.card:ℝ)^2 := by
  have hw := d.hW
  have ha := d.hA
  have hc := d.hC
  have hx := d.hH.trans_le d.hX
  have h := d.energy
  unfold PrimePair.upper at h ⊢
  have hp := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hp)
      (by positivity) (low b)) le_rfl) (Nat.cast_nonneg _)) le_rfl) ?_
  exact rise (Nat.cast_pos.mpr d.hN) (Nat.cast_le.mpr hn)
    (div_nonneg hc.le (by norm_num)) (by positivity) h

set_option maxHeartbeats 850000 in
theorem overlap (hn : d.N ≤ b.old.I.card) :
    (b.old.I.card:ℝ) * ((b.R:ℝ)/b.v.ρ +
      (2:ℝ)^d.D * X * (1 + Real.log d.L + (W:ℝ)/d.L)) ≤
      (d.G/64)*(b.old.I.card:ℝ)^2 := by
  have hg := d.hG
  rw [sq,mul_left_comm (d.G/64)]
  exact mul_le_mul_of_nonneg_left ((add_le_add (quota b d) le_rfl).trans
    (d.overlap.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))))
    (Nat.cast_nonneg _)

set_option maxHeartbeats 850000 in
noncomputable def parameters (d : Scalars X T Z A B H W) (b : Block u A B H W n)
    (hn : d.N ≤ b.old.I.card) : Parameters b.v where
  D := d.D
  a := d.a
  h := d.h
  target := d.target
  K := d.K
  degree := d.degree
  s := d.s
  m := d.m
  qmax := d.qmax
  C := d.C
  V := d.V
  G := d.G
  t := d.t
  J := d.J
  j := d.j
  L := d.L
  Q := d.Q
  H := (W:ℝ)/d.L
  Y := d.Y
  ha := d.ha
  hh := d.hh
  hG := d.hG
  hT := d.hT
  hX := b.cap.trans d.hX
  hzX := d.hzX
  cap := b.top
  hD := b.cap.trans_lt d.hD
  hJ := d.hJ
  hj := d.hj
  hL := d.hL
  hLT := d.hLT
  hQ := d.hQ
  hZ := d.hZ
  hY := d.hY
  space := by
    have hr := b.hp
    have hl := d.hL
    exact d.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b.cap) (Nat.cast_nonneg _)))
  tail := fun i hi => div_le_div_of_nonneg_right
    (by exact_mod_cast b.spread i hi) (Nat.cast_nonneg _)
  pop := by
    have ha := d.hA
    have hw := d.hW
    have hn' := d.hN
    exact d.pop.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hn)
        (low b) (by positivity) (Nat.cast_nonneg _)) (by norm_num))) (by norm_num))

  small := d.small
  floor := d.floor
  product := by
    have ht := d.hT
    rw [← div_le_iff₀ b.v.pos,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (quota b d) (by positivity)).trans
      (d.product.trans (Nat.cast_le.mpr hn))
  hC := d.hC
  hR := b.hp
  ht := d.ht
  fixed := by
    rw [← div_le_iff₀ b.v.pos,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (quota b d) (by positivity)).trans
      (d.fixed.trans (Nat.cast_le.mpr hn))
  energy := energy d b hn
  overlap := overlap d b hn
  large_fee := d.large_fee
  degree_bound := d.degree_bound
  pos := d.pos
  pair := d.pair
  count := d.count
  risk := d.risk

set_option maxHeartbeats 850000 in
theorem select {k : ℕ} (d : Scalars X T Z A B H W) (h : PrimeProduct.Window u A H)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hh : H < B^n)
    (hn : n*d.N ≤ u.I.card) :
    ∃ b : Block u A B H W n, ∃ hp : d.N ≤ b.old.I.card,
      Nonempty (PoolOutput.Result (plan (parameters d b hp))) := by
  obtain ⟨b⟩ := PrimePhase.select h d.hA d.hH d.hX d.hB hh hk d.hW hw
  have hn' : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
    exact (not_lt.mpr d.hH) hh
  have hp := Nat.le_of_mul_le_mul_left (hn.trans b.size) hn'
  exact ⟨b,hp,result _⟩

end FiveCycle.PrimeStage
end

/- Upstream section CutoffPool. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffMenu FiveCycle.CutoffFiber FiveCycle.CutoffGood FiveCycle.CutoffCarrier
open FiveCycle.PrimeStage FiveCycle.PrimeProduct FiveCycle.PrimeInput FiveCycle.PrimePhase
open FiveCycle.PaidFamily

namespace FiveCycle.CutoffPool

variable {J Z n A X T B H W U : ℕ} {s : Menu J} {u : Supply X T Z X}
    {d : Scalars X T Z U B H W}

set_option maxHeartbeats 850000 in
structure Batch (u : Supply X T Z X) (s : Menu J) (d : Scalars X T Z U B H W)
    (A n : ℕ) where
  k : Fin J
  v : Supply X T Z X
  sub : v.I ⊆ u.I
  all : ∀ i ∈ v.I, good s A Z X k i
  b : Block v U B H W n
  many : d.N ≤ b.old.I.card
  result : PoolOutput.Result (PrimeConfig.plan (parameters d b many))

set_option maxHeartbeats 850000 in
theorem select {k : ℕ} {ε : ℝ} (h : Window u U H)
    (hl : s.L^2 ≤ Z) (hs : ((exceptional s A d.D).card:ℝ) ≤
      Fintype.card (Grid d.D s.L) * ε) (hJ : 0 < J)
    (hc : feeAll X d.D Z d.j d.Y ε + (J:ℝ)*(n*d.N:ℕ) ≤ u.I.card)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hh : H < B^n) :
    Nonempty (Batch u s d A n) := by
  have hn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
    exact (not_lt.mpr d.hH) hh
  have hx : d.Y ≤ (X:ℝ)/H :=
    d.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr d.hH)
      (by exact_mod_cast Nat.le_mul_of_pos_left H d.hL))
  obtain ⟨i,v,hv,hm,hu,ha⟩ := CutoffGood.select h d.hD d.hY hx hl d.hj hs hJ
    (Nat.mul_pos hn d.hN) hc
  obtain ⟨b,hb,⟨q⟩⟩ := PrimeStage.select d hu hk hw hh hm
  exact ⟨⟨i,v,hv,ha,b,hb,q⟩⟩

variable (q : Batch u s d A n)

set_option maxHeartbeats 850000 in
theorem sub : q.result.o.g.W ⊆ u.I :=
  q.result.o.sub.trans (q.result.sub.trans (q.b.sub.trans q.sub))

set_option maxHeartbeats 850000 in
theorem point {r : ℕ} (hr : r ∈ q.result.f.S) :
    Nat.gcd (r-1) (s.E q.k)^A ≤ 2^(s.n q.k) := by
  obtain ⟨hp,_,i,hi,hd⟩ := q.result.f.carries r hr
  have hi' := q.b.sub (q.result.sub hi)
  have hz : r ∈ high Z q.b.R := q.result.high hr
  obtain ⟨_,hl,hu⟩ := mem_high.mp hz
  exact CutoffOrder.point (q.all i hi') (Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,
      mem_high.mpr ⟨hp,hl,hu.trans (q.b.cap.trans d.hX)⟩⟩)

set_option maxHeartbeats 850000 in
theorem torsion (ha : 2 ≤ A) (r) (hr : r ∈ q.result.o.g.S) :
    Nat.gcd (r-1) (s.E q.k) ≤ 2^(s.n q.k / A + 1) :=
  CutoffOrder.cap ha (point q (q.result.o.high hr))

set_option maxHeartbeats 850000 in
theorem two (ha : 2 ≤ A) (r) (hr : r ∈ q.result.o.g.S) :
    2^(r-1).factorization 2 ∣ s.E q.k :=
  CutoffOrder.two ha (point q (q.result.o.high hr))

end FiveCycle.CutoffPool
end

/- Upstream section CutoffPaid. -/
section
open scoped BigOperators Classical
open FiveCycle.CutoffMenu FiveCycle.CutoffPool FiveCycle.PrimeStage FiveCycle.PrimeInput
open FiveCycle.PaidFamily FiveCycle.MasterCrt

namespace FiveCycle.CutoffPaid

variable {J Z n A X T B H W U P V : ℕ} {s : Menu J} {u : Supply X T Z X}
    {d : Scalars X T Z U B H W} (q : Batch u s d A n)

set_option maxHeartbeats 850000 in
def count (d : Scalars X T Z U B H W) :=
  T + 4*(2^d.J + 12*d.J*T) + d.D

set_option maxHeartbeats 850000 in
theorem size : modulusD q.result.o.g ≤ 8*X^(count d) := by
  obtain ⟨F,_,hF,hsub⟩ := q.result.paid
  have hf : F.card ≤ 4*(2^d.J + 12*d.J*T) := by
    change (F.card:ℝ) ≤ 4*((2:ℝ)^d.J+12*d.J*T) at hF
    exact_mod_cast hF
  have hl : (low T).card + 1 ≤ T := by
    have ht := u.ht
    have hle := Finset.card_filter_le (Finset.Icc 3 T) Nat.Prime
    rw [Nat.card_Icc] at hle
    unfold PrimeInput.low
    omega
  have hm : (PoolRestrict.paid q.result.f).card + 1 ≤ T + 4*(2^d.J + 12*d.J*T) := by
    have hu : (PoolRestrict.paid q.result.f).card ≤ (low T).card + F.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hh : (PoolRestrict.paid q.result.o.g).card + 1 ≤ count d := by
    have hu := (Finset.card_le_card q.result.o.paid).trans (Finset.card_union_le _ _)
    have hw : (labels q.result.f q.result.o.pivot).card ≤ d.D :=
      q.result.width _ (q.result.o.sub q.result.o.old)
    unfold count
    omega
  change ((supports q.result.o.g).A ∪ (supports q.result.o.g).B).card + 1 ≤ count d at hh
  rw [Finset.card_union_of_disjoint (supports q.result.o.g).disj] at hh
  have hx := (supports q.result.o.g).large
  refine (PaidModulus.size _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega : 0 < X) hh))
  rw [pow_succ, mul_comm (X ^ _) X, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

set_option maxHeartbeats 850000 in
theorem avoids (hp : P = 1 ∨ P.Prime ∧ 5 < P)
    (h : ∀ i ∈ u.I, ¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1) :
    P.Coprime (modulusD q.result.o.g) ∧ P.Coprime (modulus q.result.o.g.S) := by
  rcases hp with rfl|⟨hp,ht⟩
  · exact ⟨Nat.coprime_one_left _,Nat.coprime_one_left _⟩
  exact PaidFamily.avoids _ hp (by omega) ht.ne fun i hi =>
    (h i (sub q hi)).resolve_right (by omega)

set_option maxHeartbeats 850000 in
def lowOrder (u : Supply X T Z X) (V : ℕ) :=
  ∀ i ∈ u.I, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ Z → (r ∣ i-1 ∨ r ∣ i+1) →
    2^(r-1).factorization 2 ∣ V

set_option maxHeartbeats 850000 in
theorem power (ha : 2 ≤ A) (he : s.E q.k ∣ V) (hv : 0 < V) (h4 : 4 ∣ V)
    (h : lowOrder u V) :
    2^(Monoid.exponent (ZMod (modulusD q.result.o.g))ˣ).factorization 2 ∣ V := by
  refine PaidModulus.power _ hv h4 fun r hr => ?_
  rcases Finset.mem_union.mp hr with hr|hr
  · obtain ⟨ho,hp,i,hi,hd⟩ := (mem_pred _).mp hr
    exact h i (sub q hi) r hp ho ((u.smooth i (sub q hi) r hp hd).trans u.hz) (.inl hd)
  obtain ⟨ho,hp,_,i,hi,hd⟩ := (mem_succ _).mp hr
  by_cases hz : r ≤ Z
  · exact h i (sub q hi) r hp ho hz (.inr hd)
  have hi' := q.b.sub (q.result.sub (q.result.o.sub hi))
  have hr : r ∈ large Z X i := Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,
      mem_high.mpr ⟨hp,lt_of_not_ge hz,u.cap i (sub q hi) r hp hd (lt_of_not_ge hz)⟩⟩
  exact (CutoffOrder.two ha (CutoffOrder.point (q.all i hi') hr)).trans he

end FiveCycle.CutoffPaid
end

/- Upstream section CleanPrice. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeCharge FiveCycle.PrimeInput FiveCycle.PoolCarrier

namespace FiveCycle.CleanPrice

variable {X Z P D m : ℕ} {I : Finset ℕ} {Y : ℝ}

set_option maxHeartbeats 850000 in
def either (I : Finset ℕ) (r : ℕ) := I.filter fun i => r ∣ i-1 ∨ r ∣ i+1

set_option maxHeartbeats 850000 in
def avoid (I : Finset ℕ) (P : ℕ) := if P = 1 then ∅ else either I P

set_option maxHeartbeats 850000 in
def lowBad (I : Finset ℕ) (Z m : ℕ) :=
  (progression (low Z) m).biUnion (either I)

set_option maxHeartbeats 850000 in
theorem low_price (h : ∀ i ∈ I, 1 < i ∧ i+1 ≤ X) (hz : Z ≤ X) (hm : 0 < m) :
    ((lowBad I Z m).card:ℝ) ≤ 2*X*((1+Real.log X)/m) := by
  have he (r) (hr : r ∈ low Z) : 1 < r ∧ r ≤ X :=
    ⟨(mem_low.mp hr).1.one_lt,(mem_low.mp hr).2.2.trans hz⟩
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PoolLarge.reciprocal he hm) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [← mul_div_assoc,mul_one]
  exact CleanLarge.bound (lt_trans Nat.zero_lt_one (he r (Finset.mem_filter.mp hr).1).1) h

set_option maxHeartbeats 850000 in
theorem price (h : ∀ i ∈ I, 1 < i ∧ i+1 ≤ X) (hi : MasterCrt.Primes I)
    (hz : 0 < Z) (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P) :
    ((avoid I P).card:ℝ) ≤ 2*(fee X Y / D) + 2*(X:ℝ)/Z := by
  have hf : 0 ≤ fee X Y := by have := Real.log_pos hy; unfold fee; positivity
  rcases hp with rfl|⟨hp,ht⟩
  · rw [avoid,if_pos rfl,Finset.card_empty,Nat.cast_zero]
    positivity
  rw [avoid,if_neg hp.ne_one]
  have hP := hp.pos
  rcases le_or_gt P Z with hu|hu
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hY : Y ≤ (X:ℝ)/P :=
      hx.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (Nat.cast_le.mpr hu))
    have single_le (J : Finset ℕ) (hj : J ⊆ I) (a : ℕ) (ha : ∀ i ∈ J, Nat.ModEq P i a) :
        (J.card:ℝ) ≤ fee X Y / D := by
      refine (single a hP hy hY (fun i hh =>
        ⟨hi i (hj hh),(Nat.le_succ i).trans (h i (hj hh)).2,ha i hh⟩)).trans ?_
      rw [Nat.totient_prime hp]
      exact div_le_div_of_nonneg_left hf (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr (by omega))
    rw [either,Finset.filter_or,two_mul]
    refine le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _)) ?_
    rw [Nat.cast_add]
    refine add_le_add (single_le _ (Finset.filter_subset _ _) 1 ?_)
      (single_le _ (Finset.filter_subset _ _) (P-1) ?_)
    · intro i hh
      obtain ⟨hh,he⟩ := Finset.mem_filter.mp hh
      exact ((Nat.modEq_iff_dvd' (h i hh).1.le).mpr he).symm
    intro i hh
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hP]
    exact (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hh).2).trans
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  exact le_add_of_nonneg_of_le (by positivity) ((CleanLarge.bound hP h).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr hu.le)))

end FiveCycle.CleanPrice
end

/- Upstream section CleanSupply. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeCharge FiveCycle.PrimeInput FiveCycle.PoolCarrier FiveCycle.CleanPrice
open FiveCycle.MasterCrt FiveCycle.NeighbourFullNeighbours

namespace FiveCycle.CleanSupply

set_option maxHeartbeats 850000 in
structure Raw (X T Z B H : ℕ) where
  I : Finset ℕ
  prime : Primes I
  signs : ∀ i ∈ I, 13 < i ∧ Residues i
  interval : ∀ i ∈ I, i+1 ≤ X ∧ X < 4*i
  ht : 3 ≤ T
  hz : T ≤ Z
  hx : Z ≤ X
  smooth : ∀ i ∈ I, ∀ r : ℕ, r.Prime → r ∣ i-1 → r ≤ T
  single : ∀ i ∈ I, modulus (medium T Z i) ≤ B * T^(medium T Z i).card
  joint : ∀ i ∈ I, modulus (medium T Z i) * modulus (large Z X i) ≤ H*T^(medium T Z i).card

variable {X T Z B H P D m k : ℕ} {Y : ℝ} (u : Raw X T Z B H)

set_option maxHeartbeats 850000 in
noncomputable def feeAll (X D Z m : ℕ) (Y : ℝ) :=
  2*(fee X Y / D) + 4*(X:ℝ)/Z + 2*X*((1+Real.log X)/m)

set_option maxHeartbeats 850000 in
noncomputable def reject (u : Raw X T Z B H) (P m : ℕ) :=
  avoid u.I P ∪ SieveSquares.bad u.I Z ∪ lowBad u.I Z m

set_option maxHeartbeats 850000 in
noncomputable def keep (u : Raw X T Z B H) (P m : ℕ) := u.I \ reject u P m

set_option maxHeartbeats 850000 in
theorem loss (hm : 0 < m) (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P) :
    (u.I.card:ℝ) ≤ (keep u P m).card + feeAll X D Z m Y := by
  have hh (i) (hi : i ∈ u.I) : 1 < i ∧ i+1 ≤ X :=
    ⟨(u.prime i hi).one_lt,(u.interval i hi).1⟩
  have hz := u.ht.trans u.hz
  have hX := hz.trans u.hx
  have hs := SieveSquares.bound u.I Z (X-1) (by omega)
    (fun i hi => ⟨(hh i hi).1,by have := (hh i hi).2; omega⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ X),Nat.cast_one,sub_add_cancel] at hs
  have hu (A B : Finset ℕ) : ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) := by
    exact_mod_cast Finset.card_union_le A B
  have he : u.I ⊆ keep u P m ∪ reject u P m := by
    intro i hi
    by_cases h : i ∈ reject u P m
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  refine (Nat.cast_le.mpr (Finset.card_le_card he)).trans ((hu _ _).trans
    (add_le_add le_rfl ?_))
  unfold reject feeAll
  exact (hu _ _).trans (add_le_add ((hu _ _).trans
    ((add_le_add (price hh u.prime (by omega) hy hx hd hp) hs).trans_eq (by ring)))
      (low_price hh u.hx hm))

set_option maxHeartbeats 850000 in
theorem conditions {i : ℕ} (hi : i ∈ keep u P (2^k)) :
    (¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1) ∧
    (∀ r : ℕ, r.Prime → Z < r → ¬r^2 ∣ i+1) ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ Z → (r ∣ i-1 ∨ r ∣ i+1) →
      2^(r-1).factorization 2 ∣ 2^k := by
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  simp only [reject,Finset.mem_union,not_or] at hn
  refine ⟨?_,?_,?_⟩
  · by_cases hp : P = 1
    · exact .inr hp
    left
    have hh := hn.1.1
    rw [avoid,if_neg hp,either,Finset.mem_filter] at hh
    exact not_or.mp fun e => hh ⟨hi,e⟩
  · intro r hr hz hd
    apply hn.1.2
    refine Finset.mem_filter.mpr ⟨hi,r,hr,hz,?_⟩
    have hl := (u.prime i hi).pos
    have he : i^2-1 = (i-1)*(i+1) := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
      have h : (l+1)^2 = l*(l+1+1)+1 := by ring
      rw [h,Nat.add_sub_cancel]
    rw [he]
    exact dvd_mul_of_dvd_right hd _
  intro r hr ho hz hh
  apply pow_dvd_pow
  by_contra! h
  have hd : 2^k ∣ r-1 := (pow_dvd_pow 2 h.le).trans (Nat.ordProj_dvd (r-1) 2)
  exact hn.2 (Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr
    ⟨mem_low.mpr ⟨hr,by have := hr.two_le; omega,hz⟩,hd⟩,Finset.mem_filter.mpr ⟨hi,hh⟩⟩)

set_option maxHeartbeats 850000 in
theorem supply (hy : 1 < Y) (hx : Y ≤ (X:ℝ)/Z)
    (hd : 0 < D) (hp : P = 1 ∨ P.Prime ∧ D < P)
    (hc : feeAll X D Z (2^k) Y < u.I.card) :
    ∃ v : Supply X T Z X, (u.I.card:ℝ) ≤ v.I.card + feeAll X D Z (2^k) Y ∧
      PrimeProduct.Window v B H ∧ CutoffPaid.lowOrder v (2^k) ∧
      ∀ i ∈ v.I, ¬P ∣ i-1 ∧ ¬P ∣ i+1 ∨ P = 1 := by
  have hh := loss u (by positivity : 0 < (2:ℕ)^k) hy hx hd hp
  have he : (keep u P (2^k)).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp (by linarith only [hh,hc] :
      (0:ℝ) < (keep u P (2^k)).card))
  have hs : keep u P (2^k) ⊆ u.I := Finset.sdiff_subset
  let v : Supply X T Z X :=
    ⟨_,he,fun _ hi => u.prime _ (hs hi),fun _ hi => u.signs _ (hs hi),
      fun _ hi => u.interval _ (hs hi),u.ht,u.hz,fun _ hi => u.smooth _ (hs hi),
      fun i hi _ _ h _ => (Nat.le_of_dvd (Nat.succ_pos i) h).trans (u.interval _ (hs hi)).1,
      fun _ hi => (conditions u hi).2.1⟩
  exact ⟨v,hh,⟨fun _ hi => u.single _ (hs hi),fun _ hi => u.joint _ (hs hi)⟩,
    fun _ hi => (conditions u hi).2.2,fun _ hi => (conditions u hi).1⟩

end FiveCycle.CleanSupply
end

/- Upstream section ScoreMiddle. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeInput FiveCycle.MasterCrt

namespace FiveCycle.ScoreMiddle

variable {T Z B i r X K H : ℕ}

set_option maxHeartbeats 650000 in
noncomputable def toll (T B r : ℕ) := (Real.log r - Real.log T) / Real.log B

set_option maxHeartbeats 650000 in
noncomputable def total (T Z B i : ℕ) :=
  ∑ r ∈ medium T Z i, toll T B r

set_option maxHeartbeats 650000 in
theorem mem (ht : 3 ≤ T) :
    r ∈ medium T Z i ↔ r.Prime ∧ T < r ∧ r ≤ Z ∧ r ∣ i+1 := by
  simp only [medium,mid,plus,Finset.mem_inter,Finset.mem_filter,mem_low,
    Nat.mem_primeFactors,Nat.succ_ne_zero,ne_eq,not_false_eq_true,and_true]
  constructor
  · rintro ⟨⟨⟨h,_,hz⟩,hl⟩,⟨_,hd⟩,_⟩
    exact ⟨h,hl,hz,hd⟩
  rintro ⟨h,hl,hz,hd⟩
  exact ⟨⟨⟨h,by omega,hz⟩,hl⟩,⟨h,hd⟩,h,by omega,hz⟩

set_option maxHeartbeats 650000 in
theorem nonneg (ht : 3 ≤ T) (hb : 1 < B) (i Z : ℕ) : 0 ≤ total T Z B i := by
  have hp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hh : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hb.le)
  exact Finset.sum_nonneg fun r hr => div_nonneg
    (sub_nonneg.mpr (Real.log_le_log hp (Nat.cast_le.mpr ((mem ht).mp hr).2.1.le))) hh

set_option maxHeartbeats 650000 in
theorem single (ht : 3 ≤ T) (hb : 1 < B) (h : total T Z B i ≤ 1) :
    modulus (medium T Z i) ≤ B*T^(medium T Z i).card := by
  have hp : 0 < T := by omega
  have hl := Real.log_pos (by exact_mod_cast hb : (1:ℝ) < B)
  have hr (r) (h : r ∈ medium T Z i) : 0 < (r:ℝ) :=
    Nat.cast_pos.mpr ((mem ht).mp h).1.pos
  have he : 0 < ∏ r ∈ medium T Z i, (r:ℝ) := Finset.prod_pos hr
  rw [total] at h
  unfold toll at h
  rw [← Finset.sum_div,div_le_iff₀ hl,one_mul,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul] at h
  rw [modulus,← Nat.cast_le (α := ℝ),Nat.cast_prod,Nat.cast_mul,Nat.cast_pow,
    ← Real.log_le_log_iff he (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_prod (fun r hr' => (hr r hr').ne')]
  linarith only [h]

set_option maxHeartbeats 650000 in
theorem joint (ht : 3 ≤ T) (hi : i+1 ≤ X) (hx : X ≤ H*T^K)
    (hk : K ≤ (medium T Z i).card) :
    modulus (medium T Z i) * modulus (large Z X i) ≤ H*T^(medium T Z i).card :=
  (Nat.le_of_dvd (Nat.succ_pos i) (PrimeProduct.divides T Z X i)).trans
    (hi.trans (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk))))

end FiveCycle.ScoreMiddle
end

/- Upstream section ScoreSieve. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeInput FiveCycle.MasterCrt FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortRange

namespace FiveCycle.ScoreSieve

variable {T Z B i M z K : ℕ} {S R : Finset ℕ}

set_option maxHeartbeats 650000 in
noncomputable def hit (R : Finset ℕ) (i q : ℕ) : ℝ :=
  (if q ∣ i then 1 else 0) + (if q ∈ R ∧ q ∣ i+1 then 1/2 else 0)

set_option maxHeartbeats 650000 in
noncomputable def score (T Z B K : ℕ) (R : Finset ℕ) (U : Family) (i : ℕ) :=
  (2:ℝ)^K * eval U (hit R i) + eval U (hit ∅ i) * ScoreMiddle.total T Z B i

set_option maxHeartbeats 650000 in
theorem range (R : Finset ℕ) (i : ℕ) (hp : Primes S) :
    ∀ q ∈ S, 0 ≤ hit R i q ∧ hit R i q ≤ 1 := by
  intro q hq
  have he (hd : q ∣ i) (hh : q ∈ R ∧ q ∣ i+1) : False :=
    (hp q hq).not_dvd_one ((Nat.dvd_add_right hd).mp hh.2)
  unfold hit
  split_ifs with h hh <;> first | exact (he h hh).elim | norm_num

variable {a : Pack S M z}

set_option maxHeartbeats 650000 in
theorem nonneg (ha : Valid a) (hp : Primes S) (ht : 3 ≤ T) (hb : 1 < B)
    (Z K : ℕ) (R : Finset ℕ) (i : ℕ) :
    0 ≤ score T Z B K R a.U i := by
  have he (F : Finset ℕ) : 0 ≤ eval a.U (hit F i) :=
    (ha _ (range F i hp)).pos.trans (ha _ (range F i hp)).hi
  exact add_nonneg (mul_nonneg (by positivity) (he R))
    (mul_nonneg (he ∅) (ScoreMiddle.nonneg ht hb i Z))

set_option maxHeartbeats 650000 in
theorem prime (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i) (R : Finset ℕ) :
    model S (hit R i) = (1/2:ℝ)^(S.filter fun q => q ∈ R ∧ q ∣ i+1).card := by
  rw [model,← Finset.prod_const,Finset.prod_filter]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hd : ¬q ∣ i := fun h =>
    (hs q hq).ne ((Nat.prime_dvd_prime_iff_eq (hp q hq) hi).mp h)
  rw [hit,if_neg hd,zero_add]
  split <;> norm_num

set_option maxHeartbeats 650000 in
theorem basic (ha : Valid a) (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i) :
    1 ≤ eval a.U (hit ∅ i) := by
  apply le_trans _ (ha _ (range ∅ i hp)).hi
  simp [prime hp hi hs]

set_option maxHeartbeats 650000 in
theorem enough (ha : Valid a) (hp : Primes S) (hi : i.Prime) (hs : ∀ q ∈ S, q < i)
    (ht : 3 ≤ T) (hb : 1 < B) (hr : R ⊆ mid T Z)
    (h : score T Z B K R a.U i < 1) :
    ScoreMiddle.total T Z B i ≤ 1 ∧ K ≤ (medium T Z i).card := by
  have he := ha _ (range R i hp)
  have hn := ScoreMiddle.nonneg ht hb i Z
  unfold score at h
  constructor
  · have hh := mul_le_mul_of_nonneg_right (basic ha hp hi hs) hn
    linarith only [hh,h,mul_nonneg (by positivity : 0 ≤ (2:ℝ)^K) (he.pos.trans he.hi)]
  by_contra! hh
  have hu : (S.filter fun q => q ∈ R ∧ q ∣ i+1) ⊆ medium T Z i := by
    intro q hq
    obtain ⟨hl,hm,hd⟩ := Finset.mem_filter.mp hq
    have hg := hr hm
    exact Finset.mem_inter.mpr ⟨hg,Finset.mem_inter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp q hl,hd,by omega⟩,(Finset.mem_filter.mp hg).1⟩⟩
  have hm : 1 ≤ (2:ℝ)^K * eval a.U (hit R i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he.hi (by positivity))
    rw [prime hp hi hs,div_pow,one_pow,← mul_div_assoc,mul_one,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hu).trans hh.le)
  exact (not_le.mpr h) (hm.trans (le_add_of_nonneg_right (mul_nonneg
    (zero_le_one.trans (basic ha hp hi hs)) hn)))

end FiveCycle.ScoreSieve
end

/- Upstream section ScoreModel. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortRange FiveCycle.MasterCrt

namespace FiveCycle.ScoreModel

variable {S R : Finset ℕ} {M z r : ℕ} {a : Pack S M z} {e : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def scale (R : Finset ℕ) (q : ℕ) : ℝ :=
  (1 + if q ∈ R then 1/2 else 0) / q.totient

set_option maxHeartbeats 650000 in
noncomputable def factor (u q : ℕ) : ℝ := if q ∣ u then 1 + 6/(q:ℝ) else 1
set_option maxHeartbeats 650000 in
noncomputable def price (S : Finset ℕ) (u : ℕ) := ∏ q ∈ S, factor u q

set_option maxHeartbeats 650000 in
noncomputable def mask (R : Finset ℕ) (u q : ℕ) : ℝ :=
  if q ∣ u then 0 else scale R q

set_option maxHeartbeats 650000 in
theorem point (R : Finset ℕ) {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) :
    0 ≤ scale R q ∧ scale R q ≤ 1/2 ∧ scale R q ≤ 3/q := by
  have hh : (5:ℝ) ≤ q := by exact_mod_cast hq
  have h : (0:ℝ) < q-1 := by linarith
  have hu : (0:ℝ) < q := by linarith
  rw [scale,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  split <;> refine ⟨by positivity,?_,?_⟩ <;> field_simp <;> linarith

set_option maxHeartbeats 650000 in
theorem one (R : Finset ℕ) (u : ℕ) {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) :
    1 - mask R u q ≤ (1-scale R q)*factor u q := by
  rw [mask,factor]
  split
  · have hh : (5:ℝ) ≤ q := by exact_mod_cast hq
    have hu : (0:ℝ) < q := by linarith
    have h : (0:ℝ) < q-1 := by linarith
    rw [scale,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
    split <;> field_simp <;> nlinarith
  exact le_of_eq (mul_one _).symm

set_option maxHeartbeats 650000 in
theorem smaller {R' : Finset ℕ} (hr : R' ⊆ R) (u q : ℕ) :
    0 ≤ mask R' u q ∧ mask R' u q ≤ scale R q := by
  have hp (F) : 0 ≤ scale F q := by unfold scale; split <;> positivity
  unfold mask
  split
  · exact ⟨le_rfl,hp R⟩
  refine ⟨hp R',div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (Nat.cast_nonneg _)⟩
  split_ifs with h h' <;> norm_num
  exact (h' (hr h)).elim

set_option maxHeartbeats 650000 in
theorem bound (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (R : Finset ℕ) (u : ℕ) :
    model S (mask R u) ≤ model S (scale R)*price S u := by
  rw [model,model,price,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun q hq => sub_nonneg.mpr ?_)
    (fun q hq => one R u (hp q hq) (hS q hq))
  exact (smaller (Finset.Subset.rfl (s := R)) u q).2.trans
    ((point R (hp q hq) (hS q hq)).2.1.trans (by norm_num))

end FiveCycle.ScoreModel
end

/- Upstream section ScoreMask. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortRange FiveCycle.MasterCrt FiveCycle.ScoreModel

namespace FiveCycle.ScoreMask

variable {S R : Finset ℕ} {M z r : ℕ} {a : Pack S M z} {e : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def strike (r u q : ℕ) :=
  if q = r then (0:ℝ) else mask ∅ u q

set_option maxHeartbeats 650000 in
theorem uniform (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (hz : 1 ≤ z)
    (hs : ∀ i ∈ S, i ≤ z) (n : ℕ) (hn : Even n) (R : Finset ℕ) :
    ∃ a : Pack S (z^(2*n+4)) z, Valid a ∧ Error a (scale R) (ShortTail.fee n) :=
  ShortSieve.uniform z hz S hp hs n hn (scale R) (fun q h => point R (hp q h) (hS q h))

set_option maxHeartbeats 650000 in
theorem eff (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (u : ℕ) :
    eval a.U (mask R u) ≤ model S (scale R)*price S u / (1-e) := by
  refine (ScoreAffine.control ha hu he ?_ (fun q _ => smaller Finset.Subset.rfl u q)).trans
    (div_le_div_of_nonneg_right (bound hp hS R u) (sub_nonneg.mpr he.le))
  intro q hq
  have hh := point R (hp q hq) (hS q hq)
  exact ⟨hh.1,hh.2.1.trans_lt (by norm_num)⟩

set_option maxHeartbeats 650000 in
theorem strike_model (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (hr : r ∈ S) (u : ℕ) :
    model S (strike r u) / (r.totient:ℝ) ≤
      model S (scale ∅)*price S u / ((r:ℝ)-2) := by
  have hp' := hp r hr
  have h5 : (5:ℝ) ≤ r := by exact_mod_cast hS _ hr
  have ht := Nat.totient_pos.mpr hp'.pos
  have h2 : (0:ℝ) < r-2 := by linarith
  have hs : (0:ℝ) < r-1 := by linarith
  have hf : 1 ≤ factor u r := by unfold factor; split <;> simp; positivity
  have hn : 0 ≤ model (S.erase r) (mask ∅ u) := by
    refine Finset.prod_nonneg fun q hq => sub_nonneg.mpr ?_
    have h := (Finset.mem_erase.mp hq).2
    exact (smaller (Finset.Subset.rfl (s := ∅)) u q).2.trans
      ((point ∅ (hp q h) (hS q h)).2.1.trans (by norm_num))
  have hm : model S (strike r u) = model (S.erase r) (mask ∅ u) := by
    rw [model,← Finset.mul_prod_erase S _ hr,show strike r u r = 0 by simp [strike],
      sub_zero,one_mul]
    exact Finset.prod_congr rfl fun q hq => by
      rw [strike,if_neg (Finset.mem_erase.mp hq).1]
  have hl := bound (S := S.erase r) (fun q h => hp _ (Finset.mem_erase.mp h).2)
    (fun q h => hS q (Finset.mem_erase.mp h).2) ∅ u
  rw [hm,show model S (scale ∅) = ∏ q ∈ S, (1-scale ∅ q) from rfl,price,← Finset.mul_prod_erase S (fun q => 1 - scale ∅ q) hr,
    ← Finset.mul_prod_erase S (factor u) hr,mul_mul_mul_comm]
  change _ ≤ (1-scale ∅ r)*factor u r*(model (S.erase r) (scale ∅)*price (S.erase r) u) / _
  have hid : (1-scale ∅ r) * (r.totient:ℝ) = r-2 := by
    simp only [scale,Finset.notMem_empty,if_false,add_zero,Nat.totient_prime hp',
      Nat.cast_sub hp'.pos,Nat.cast_one]
    field_simp
    ring
  rw [div_le_div_iff₀ (by positivity) h2]
  have hm' := mul_le_mul_of_nonneg_right
    (hl.trans (le_mul_of_one_le_left (hn.trans hl) hf)) h2.le
  refine hm'.trans_eq ?_
  rw [← hid]
  ring

set_option maxHeartbeats 650000 in
theorem marked (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hr : r ∈ S) (u : ℕ) :
    eval a.U (strike r u) / (r.totient:ℝ) ≤
      model S (scale ∅)*price S u / ((r:ℝ)-2) / (1-e) := by
  have hh (q) (hq : q ∈ S) : 0 ≤ scale R q ∧ scale R q < 1 := by
    have h := point R (hp q hq) (hS q hq)
    exact ⟨h.1,h.2.1.trans_lt (by norm_num)⟩
  have hs (q) (hq : q ∈ S) : 0 ≤ strike r u q ∧ strike r u q ≤ scale R q := by
    rw [strike]
    split
    · exact ⟨le_rfl,(hh q hq).1⟩
    exact smaller (Finset.empty_subset R) u q
  refine (div_le_div_of_nonneg_right (ScoreAffine.control ha hu he hh hs)
    (Nat.cast_nonneg _)).trans ?_
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (strike_model hp hS hr u) (sub_nonneg.mpr he.le)

end FiveCycle.ScoreMask
end

/- Upstream section ScoreRaw. -/
section
open scoped BigOperators Classical
open FiveCycle.PrimeInput FiveCycle.MasterCrt FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortRange
open FiveCycle.NeighbourFullNeighbours FiveCycle.ScoreSieve

namespace FiveCycle.ScoreRaw

variable {T Z B X H M z K : ℕ} {S R : Finset ℕ} {a : Pack S M z}

set_option maxHeartbeats 650000 in
structure Source (X T Z B H K : ℕ) (S R : Finset ℕ) where
  I : Finset ℕ
  F : Finset ℕ
  w : ℕ → ℝ
  V : ℝ
  ht : 3 ≤ T
  hz : T ≤ Z
  hx : Z ≤ X
  hb : 1 < B
  hk : X ≤ H*T^K
  prime : Primes I
  signs : ∀ i ∈ I, 13 < i ∧ Residues i
  interval : ∀ i ∈ I, i+1 ≤ X ∧ X < 4*i
  small : ∀ i ∈ I, ∀ q ∈ S, q < i
  hp : Primes S
  hr : R ⊆ mid T Z
  pred : ∀ i ∈ I, i-1 ∈ F
  pos : ∀ u ∈ F, 0 ≤ w u
  cap : ∀ u ∈ F, w u ≤ V
  smooth : ∀ u ∈ F, 0 < w u → ∀ r : ℕ, r.Prime → r ∣ u → r ≤ T

variable (b : Source X T Z B H K S R)

set_option maxHeartbeats 650000 in
noncomputable def lower := ∑ i ∈ b.I, b.w (i-1)
set_option maxHeartbeats 650000 in
noncomputable def upper (a : Pack S M z) :=
  ∑ u ∈ b.F, b.w u * score T Z B K R a.U (u+1)
set_option maxHeartbeats 650000 in
noncomputable def selected (a : Pack S M z) :=
  b.I.filter fun i => 0 < b.w (i-1) ∧ score T Z B K R a.U i < 1

set_option maxHeartbeats 650000 in
theorem loss (ha : Valid a) :
    lower b ≤ upper b a + (selected b a).card*b.V := by
  let f (u : ℕ) := b.w u * score T Z B K R a.U (u+1)
  have hn (u) (hu : u ∈ b.F) : 0 ≤ f u :=
    mul_nonneg (b.pos u hu) (ScoreSieve.nonneg ha b.hp b.ht b.hb Z K R _)
  have hm : b.I.image (fun i => i-1) ⊆ b.F := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact b.pred _ hi
  have he : Set.InjOn (fun i => i-1) (b.I : Set ℕ) := by
    intro i hi j hj hh
    exact (Nat.sub_add_cancel (b.prime i hi).pos).symm.trans
      ((congrArg (fun t => t+1) hh).trans (Nat.sub_add_cancel (b.prime j hj).pos))
  have hs : (∑ i ∈ b.I, f (i-1)) ≤ upper b a := by
    rw [← Finset.sum_image he]
    exact Finset.sum_le_sum_of_subset_of_nonneg hm (fun u h _ => hn _ h)
  refine le_trans ?_ (add_le_add hs le_rfl)
  rw [← nsmul_eq_mul,← Finset.sum_const,selected,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hw := b.pred i hi
  have hh := hn _ hw
  split
  · exact (b.cap _ hw).trans (le_add_of_nonneg_left hh)
  rename_i h
  rw [add_zero]
  by_cases hp : 0 < b.w (i-1)
  · have hs' := le_of_not_gt (fun hl => h ⟨hp,hl⟩)
    rw [show f (i-1) = b.w (i-1)*score T Z B K R a.U i by
      unfold f; rw [Nat.sub_add_cancel (b.prime i hi).pos]]
    exact le_mul_of_one_le_right hp.le hs'
  exact (le_of_not_gt hp).trans hh

set_option maxHeartbeats 650000 in
noncomputable def raw (ha : Valid a) : CleanSupply.Raw X T Z B H where
  I := selected b a
  ht := b.ht
  hz := b.hz
  hx := b.hx
  prime _ h := b.prime _ (Finset.mem_filter.mp h).1
  signs _ h := b.signs _ (Finset.mem_filter.mp h).1
  interval _ h := b.interval _ (Finset.mem_filter.mp h).1
  smooth i h := b.smooth _ (b.pred i (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2.1
  single := by
    intro i hi
    obtain ⟨hi,_,h⟩ := Finset.mem_filter.mp hi
    exact ScoreMiddle.single b.ht b.hb (enough ha b.hp (b.prime i hi)
      (b.small i hi) b.ht b.hb b.hr h).1
  joint := by
    intro i hi
    obtain ⟨hi,_,h⟩ := Finset.mem_filter.mp hi
    exact ScoreMiddle.joint b.ht (b.interval i hi).1 b.hk (enough ha b.hp (b.prime i hi)
      (b.small i hi) b.ht b.hb b.hr h).2

set_option maxHeartbeats 650000 in
theorem size (ha : Valid a) (hv : 0 < b.V) {N : ℝ}
    (h : upper b a + N*b.V ≤ lower b) : N ≤ ((raw b ha).I.card:ℝ) :=
  le_of_mul_le_mul_right (le_of_add_le_add_left (h.trans (loss b ha))) hv

end FiveCycle.ScoreRaw
end

/- Upstream section ScoreEstimate. -/
section
open scoped BigOperators Classical
open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortRange FiveCycle.MasterCrt FiveCycle.ScoreModel
open FiveCycle.ScoreMask FiveCycle.ScoreSieve FiveCycle.PrimeInput FiveCycle.ScoreMiddle

namespace FiveCycle.ScoreEstimate

variable {X T Z B H K : ℕ} {S R : Finset ℕ} {M z : ℕ} {a : Pack S M z} {e : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def predicted (T Z B K : ℕ) (R : Finset ℕ) (U : Family) (u : ℕ) :=
  (2:ℝ)^K * eval U (mask R u) +
    ∑ r ∈ mid T Z, toll T B r * (eval U (strike r u) / (r.totient:ℝ))

set_option maxHeartbeats 650000 in
noncomputable def rate (T Z B K : ℕ) (S R : Finset ℕ) :=
  (2:ℝ)^K * model S (scale R) +
    model S (scale ∅) * ∑ r ∈ mid T Z, toll T B r / ((r:ℝ)-2)

set_option maxHeartbeats 650000 in
theorem toll_pos (ht : 3 ≤ T) (hb : 1 < B) (r) (hr : r ∈ mid T Z) :
    0 ≤ toll T B r := by
  have hh : 0 < T := by omega
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (Finset.mem_filter.mp hr).2.le)))
    (Real.log_nonneg (by exact_mod_cast hb.le))

set_option maxHeartbeats 650000 in
theorem main (hp : Primes S) (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1)
    (ht : 3 ≤ T) (hb : 1 < B) (hs : mid T Z ⊆ S) (K u : ℕ) :
    predicted T Z B K R a.U u ≤ price S u / (1-e) * rate T Z B K S R := by
  unfold predicted rate
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left (eff hp hS ha hu he u)
    (by positivity)).trans_eq (by ring)) ?_
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  exact (mul_le_mul_of_nonneg_left (marked hp hS ha hu he (hs hr) u)
    (toll_pos ht hb r hr)).trans_eq (by ring)

variable (b : ScoreRaw.Source X T Z B H K S R)
set_option maxHeartbeats 650000 in
noncomputable def bulk := ∑ u ∈ b.F, b.w u * price S u

set_option maxHeartbeats 650000 in
noncomputable def residual (a : Pack S M z) :=
  ∑ u ∈ b.F, b.w u * (score T Z B K R a.U (u+1) - predicted T Z B K R a.U u)

set_option maxHeartbeats 650000 in
theorem upper (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hs : mid T Z ⊆ S) :
    ScoreRaw.upper b a ≤ residual b a + bulk b / (1-e) * rate T Z B K S R := by
  rw [ScoreRaw.upper,residual,bulk,Finset.sum_div,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu' => ?_
  have h := mul_le_mul_of_nonneg_left (main b.hp hS ha hu he b.ht b.hb hs K u)
    (b.pos u hu')
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

set_option maxHeartbeats 650000 in
theorem size (hS : ∀ q ∈ S, 5 ≤ q) (ha : Valid a)
    (hu : Error a (scale R) e) (he : e < 1) (hs : mid T Z ⊆ S)
    (hv : 0 < b.V) {N : ℝ} (h : residual b a + bulk b / (1-e) * rate T Z B K S R +
      N*b.V ≤ ScoreRaw.lower b) : N ≤ ((ScoreRaw.raw b ha).I.card:ℝ) :=
  ScoreRaw.size b ha hv ((add_le_add (upper b hS ha hu he hs) le_rfl).trans h)

end FiveCycle.ScoreEstimate
end

/- Upstream section ScoreCrt. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.ScoreModel FiveCycle.ScoreSieve

namespace FiveCycle.ScoreCrt

variable {F V R : Finset ℕ} {w : ℕ → ℝ} {m q b d : ℕ} {E : ℝ}

set_option maxHeartbeats 650000 in
noncomputable def avg (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :=
  (∑ u ∈ F with u.Coprime d, w u) / (d.totient:ℝ)

set_option maxHeartbeats 650000 in
def Dist (F : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) (E : ℝ) :=
  ∀ b : ℕ, b.Coprime d → |(∑ u ∈ F with d ∣ u+b, w u) - avg F w d| ≤ E

set_option maxHeartbeats 650000 in
noncomputable def half (R : Finset ℕ) (q : ℕ) : ℝ := if q ∈ R then 1/2 else 0
set_option maxHeartbeats 650000 in
noncomputable def cost (R V : Finset ℕ) := ∏ q ∈ V, (1 + half R q)

set_option maxHeartbeats 650000 in
noncomputable def side (F : Finset ℕ) (w : ℕ → ℝ) (R V : Finset ℕ) (m b : ℕ) :=
  ∑ u ∈ F with m ∣ u+b, w u * ∏ q ∈ V, hit R (u+1) q

set_option maxHeartbeats 650000 in
theorem pair (hc : m.Coprime q) (hb : b.Coprime m) {a : ℕ} (ha : a.Coprime q) :
    ∃ c : ℕ, c.Coprime (m*q) ∧ ∀ u : ℕ, m*q ∣ u+c ↔ m ∣ u+b ∧ q ∣ u+a := by
  obtain ⟨c,hm,hq⟩ := Nat.chineseRemainder hc b a
  refine ⟨c,Nat.coprime_mul_iff_right.mpr ⟨hm.gcd_eq.trans hb,hq.gcd_eq.trans ha⟩,?_⟩
  intro u
  rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_and_modEq_iff_modEq_mul hc,
    Nat.modEq_zero_iff_dvd,Nat.modEq_zero_iff_dvd]
  exact and_congr ((hm.add_left u).dvd_iff dvd_rfl) ((hq.add_left u).dvd_iff dvd_rfl)

set_option maxHeartbeats 650000 in
private theorem add_prime (R : Finset ℕ) (hn : q ∉ V) {c e : ℕ}
    (h1 : ∀ u : ℕ, m*q ∣ u+c ↔ m ∣ u+b ∧ q ∣ u+1)
    (h2 : ∀ u : ℕ, m*q ∣ u+e ↔ m ∣ u+b ∧ q ∣ u+2) :
    side F w R (insert q V) m b =
      side F w R V (m*q) c + half R q * side F w R V (m*q) e := by
  simp only [side,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Finset.prod_insert hn,h1,h2,hit,half,show u+1+1 = u+2 by rfl]
  by_cases hm : m ∣ u+b
  · simp only [hm,ite_true,true_and]
    by_cases hr : q ∈ R <;> by_cases hj : q ∣ u+2 <;> simp [hr,hj]
    split <;> ring
  simp [hm]

set_option maxHeartbeats 650000 in
private theorem combine {x y A B e : ℝ} (he : 0 ≤ e)
    (hx : |x - A| ≤ B) (hy : |y - A| ≤ B) :
    |x + e*y - (1+e)*A| ≤ (1+e)*B := by
  rw [show x+e*y-(1+e)*A = (x-A)+e*(y-A) by ring,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left hy he

set_option maxHeartbeats 650000 in
theorem expand (R : Finset ℕ) (hp : Primes V) (hs : ∀ q ∈ V, 5 ≤ q)
    (hc : ∀ q ∈ V, m.Coprime q) (hb : b.Coprime m)
    (hd : d = m * modulus V) (h : Dist F w d E) :
    |side F w R V m b - cost R V * avg F w d| ≤ cost R V * E := by
  induction V using Finset.induction_on generalizing m b with
  | empty =>
    simp [modulus] at hd
    subst d
    simpa [side,cost] using h b hb
  | @insert q V hn ih =>
    have hq := Finset.mem_insert_self q V
    have hu := hp q hq
    have h5 := hs q hq
    have ht (r) (hr : r ∈ V) : r ∈ insert q V := Finset.mem_insert_of_mem hr
    have hd' : d = m*q * modulus V := by
      rw [hd,modulus,Finset.prod_insert hn,mul_assoc]
    have hc' (r) (hr : r ∈ V) : (m*q).Coprime r := by
      refine Nat.coprime_mul_iff_left.mpr ⟨hc r (ht r hr),?_⟩
      exact (Nat.coprime_primes hu (hp r (ht r hr))).mpr (fun he => hn (he.symm ▸ hr))
    have ih' (c) (hh : Nat.Coprime c (m*q)) :=
      ih (fun r hr => hp r (ht r hr)) (fun r hr => hs r (ht r hr)) hc' hh hd'
    have htwo : Nat.Coprime 2 q :=
      (hu.coprime_iff_not_dvd.mpr (fun he => by
        have := Nat.le_of_dvd (by decide : 0 < 2) he
        omega)).symm
    obtain ⟨c,hc1,h1⟩ := pair (hc _ hq) hb (Nat.coprime_one_left q)
    obtain ⟨e,he,h2⟩ := pair (hc _ hq) hb htwo
    rw [add_prime R hn h1 h2,show cost R (insert q V) = (1+half R q)*cost R V by
      rw [cost,Finset.prod_insert hn]; rfl,mul_assoc,mul_assoc]
    exact combine (by unfold half; split <;> norm_num) (ih' c hc1) (ih' e he)

end FiveCycle.ScoreCrt
end
