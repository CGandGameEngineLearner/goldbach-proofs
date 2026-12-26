import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band24A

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


/- Upstream section TagRange. -/
section
open scoped BigOperators
open FiveCycle.BoxDyadic FiveCycle.BandGrid FiveCycle.BandFamily FiveCycle.TagChoice

namespace FiveCycle.TagRange

set_option maxHeartbeats 650000 in
theorem bounds {s m K : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < bits s m) (hg : max (K+3) 32 ≤ g K (bits s m))
    (h : Family K (bits s m) I P) (hK : 1 ≤ K) (f : Tags I P) :
    let b := bits s m
    let y := Nat.log 2 (product f)
    (∑ i ∈ I, lo K b i) ≤ y ∧ y ≤ (∑ i ∈ I, hi K b i) ∧
      b ≤ y^10 ∧ y+3 ≤ SlotCut.index s m := by
  let b := bits s m
  let y := Nat.log 2 (product f)
  change (∑ i ∈ I, lo K b i) ≤ y ∧ y ≤ (∑ i ∈ I, hi K b i) ∧
    b ≤ y^10 ∧ y+3 ≤ SlotCut.index s m
  have hg1 : K+3 ≤ g K b := (le_max_left _ _).trans hg
  have hg2 : 1 ≤ g K b := (by decide : 1 ≤ 32).trans ((le_max_right _ _).trans hg)
  have htag (i : ℕ) (hI : i ∈ I) :
      (2:ℕ)^(lo K b i) < extend f i ∧ extend f i ≤ (2:ℕ)^(hi K b i) :=
    Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band i hI (extend_mem f i hI))).1
  have hpos : 0 < product f := TagChoice.positive
    (fun i hI p hp => (Finset.mem_filter.mp (h.band i hI hp)).2) f
  have hpow : (2:ℕ)^y ≤ product f := Nat.pow_log_le_self 2 hpos.ne'
  have hlo : (2:ℕ)^(∑ i ∈ I, lo K b i) ≤ product f := calc
    _ = ∏ i ∈ I, (2:ℕ)^(lo K b i) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ i ∈ I, extend f i := Finset.prod_le_prod' (fun i hi => (htag i hi).1.le)
    _ = _ := extend_prod f
  have hhi : product f ≤ (2:ℕ)^(∑ i ∈ I, hi K b i) := calc
    _ = ∏ i ∈ I, extend f i := (extend_prod f).symm
    _ ≤ ∏ i ∈ I, (2:ℕ)^(hi K b i) := Finset.prod_le_prod' (fun i hi => (htag i hi).2)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]
  have hyl : (∑ i ∈ I, lo K b i) ≤ y := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo
  have hyh : y ≤ (∑ i ∈ I, hi K b i) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans hhi)
  have hn : I.Nonempty := Finset.card_pos.mp (by rw [h.card]; exact hK)
  obtain ⟨i, hi⟩ := hn
  have hiK := Nat.le_of_lt_succ (Finset.mem_range.mp (h.small hi))
  have hyi : lo K b i ≤ y :=
    (Finset.single_le_sum (fun (j : ℕ) (_ : j ∈ I) => Nat.zero_le (lo K b j)) hi).trans hyl
  have hyb : b ≤ y^10 :=
    (BandGrid.limits hb hg2 hiK).1.le.trans (Nat.pow_le_pow_left hyi 10)
  refine ⟨hyl, hyh, hyb, ?_⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2:ℕ)^(y+3) = 8*2^y := by rw [pow_add, show (2:ℕ)^3 = 8 by decide, mul_comm]
    _ ≤ 8*product f := Nat.mul_le_mul_left _ hpow
    _ ≤ _ := TagSize.bound hb hg1 h f

end FiveCycle.TagRange
end

/- Upstream section ArcTags. -/
section
open scoped BigOperators Classical

namespace FiveCycle.ArcTags

open FiveCycle.BoxDyadic FiveCycle.BandGrid FiveCycle.BandFamily FiveCycle.TagChoice

set_option maxHeartbeats 850000 in
theorem bounds {s m K y : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}
    (hb : 0 < bits s m) (hK : 1 ≤ K) (hg : K+2244 ≤ g K (bits s m))
    (h : Family K (bits s m) I P) :
    ∀ a ∈ PairTags.tags I P y, 1 < a ∧ 2^y ≤ a ∧ a < 2*2^y ∧
      ∀ q : ℕ, q.Prime → q ∣ a → (bits s m)^224 < q ∧ q ≤ SlotCut.W s m := by
  intro a ha
  obtain ⟨hpos, hlo, hhi, _⟩ := PairTags.bounds h (by omega) y a ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have hy : Nat.log 2 (product f) = y := (Finset.mem_filter.mp hf).2
  have hmax : max (K+3) 32 ≤ g K (bits s m) := max_le (by omega) (by omega)
  have hyi : y+3 ≤ SlotCut.index s m := by
    simpa only [hy] using (TagRange.bounds hb hmax h hK f).2.2.2
  have hW : 2*2^y ≤ SlotCut.W s m := by
    change 2*2^y ≤ 2^SlotCut.index s m
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp (j : ↥I) : (f j).val.Prime :=
    (Finset.mem_filter.mp (h.band _ j.property (f j).property)).2
  have hI : I.Nonempty := Finset.card_pos.mp (by rw [h.card]; exact hK)
  obtain ⟨i, hi⟩ := hI
  let j : ↥I := ⟨i, hi⟩
  have hdiv : (f j).val ∣ product f :=
    Finset.dvd_prod_of_mem (fun v => (f v).val) (Finset.mem_univ j)
  have hgt : 1 < product f := (hp j).one_lt.trans_le (Nat.le_of_dvd hpos hdiv)
  refine ⟨hgt, hlo, hhi, ?_⟩
  intro q hq hqd
  obtain ⟨j', _, hj'⟩ := (hq.prime.dvd_finsetProd_iff (fun v => (f v).val)).mp hqd
  have he := ((Nat.dvd_prime (hp j')).mp hj').resolve_left hq.ne_one
  have hband := Finset.mem_filter.mp (h.band _ j'.property (f j').property)
  have hl := (BandSize.lower (K := K) (b := bits s m) (C := 224) (by omega) j').2.trans_lt
    (Finset.mem_Ioc.mp hband.1).1
  exact ⟨by simpa only [he] using hl, (Nat.le_of_dvd hpos hqd).trans (hhi.le.trans hW)⟩

end FiveCycle.ArcTags
end

/- Upstream section RareDyad. -/
section
open scoped BigOperators Classical

namespace FiveCycle.RareDyad

open FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.BandGrid FiveCycle.SignalPhase FiveCycle.ArcTask
open FiveCycle.ArcGrid FiveCycle.PairTags FiveCycle.SignalBound
variable {s n K y : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
theorem bounds (hb : 32 ≤ bits s n) (hK : 1 ≤ K) (hg : K+2244 ≤ g K (bits s n))
    (h : Family K (bits s n) I P) (ha : (tags I P y).Nonempty) :
    bits s n ≤ y^10 ∧ y^4 ≤ bits s n := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨f,hf,_⟩ := Finset.mem_image.mp ha
  have he := (Finset.mem_filter.mp hf).2
  obtain ⟨_,_,hl,hu⟩ := TagRange.bounds (by omega : 0 < bits s n) (by omega) h hK f
  rw [he] at hl hu
  exact ⟨hl,(SlotCut.root _ _ _).mp (by omega)⟩

set_option maxHeartbeats 850000 in
theorem count {G q : ℕ} [NeZero G] [NeZero q]
    (hb : 32 ≤ bits s n) (hK : 1 ≤ K) (hg : K+2244 ≤ g K (bits s n))
    (h : Family K (bits s n) I P) (r : ℤ) (z : ZMod q) :
    let b := bits s n
    (rare b (freq (degree b)) (short G r (period b) (2^y) (tags I P y) z)).card ≤
      2^RareExponent.E b y K := by
  intro b
  have ht := ArcTags.bounds (y := y) (by omega : 0 < bits s n) hK hg h
  have hp (i : ℕ) (hi : i ∈ I) (p : ℕ) (hp : p ∈ P i) : p.Prime :=
    (Finset.mem_filter.mp (h.band i hi hp)).2
  exact (RareCount.bound (G := G) (A := tags I P y) (y := y) (I := I) (U := P)
    (Finset.Subset.refl _) h.card hp (fun a ha => ⟨(ht a ha).2.1,(ht a ha).2.2.1⟩)
    hb rfl rfl rfl rfl rfl r z).trans (RareExponent.bound rfl rfl)

end FiveCycle.RareDyad
end

/- Upstream section RareSmall. -/
section
namespace FiveCycle.RareSmall

set_option maxHeartbeats 850000 in
def C (K : ℕ) : ℕ := 1004 + K*(1+(Nat.log 2 K+1))

set_option maxHeartbeats 850000 in
private theorem exponent_bound {b y K : ℕ} (hJ : 0 < b/(y+1))
    (hr : b % (y+1) ≤ b/(y+1)) :
    RareExponent.E b y K ≤ C K*(Nat.log 2 b+1)*(b/(y+1)) := by
  let lam := Nat.log 2 b+1
  let kap := Nat.log 2 K+1
  let J := b/(y+1)
  have hlam : 0 < lam := Nat.succ_pos _
  have hbase : 9+289*lam ≤ 298*lam*J :=
    (show 9+289*lam ≤ 298*lam by omega).trans (Nat.le_mul_of_pos_right _ hJ)
  have hkap : kap ≤ kap*lam := Nat.le_mul_of_pos_right _ hlam
  have hco : K*(lam+kap) ≤ (K*(1+kap))*lam := calc
    _ ≤ K*(lam + kap*lam) := Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hkap)
    _ = _ := by ring
  have hh : 704*lam + K*(lam+kap) + 1 ≤ 704*lam + (K*(1+kap))*lam + lam :=
    Nat.add_le_add (Nat.add_le_add le_rfl hco) hlam
  have hr' : b % (y+1) ≤ lam*J := hr.trans (Nat.le_mul_of_pos_left _ hlam)
  change 9+289*lam+(704*lam+K*(lam+kap)+1)*J+b % (y+1) ≤
    (1004+K*(1+kap))*lam*J
  calc
    _ ≤ 298*lam*J+(704*lam+(K*(1+kap))*lam+lam)*J+lam*J :=
      Nat.add_le_add (Nat.add_le_add hbase (Nat.mul_le_mul_right J hh)) hr'
    _ = _ := by ring

set_option maxHeartbeats 850000 in
theorem bound {b y K : ℕ} (hb : 32 ≤ b) (hby : b ≤ y^10) (hyb : y^4 ≤ b)
    (hC : (C K*(Nat.log 2 b+1))^20 ≤ b) : (RareExponent.E b y K)^20 ≤ b^19 := by
  let J := b/(y+1)
  let lam := Nat.log 2 b+1
  have hy : 2 ≤ y := by
    by_contra hn
    have ht := Nat.pow_le_pow_left (show y ≤ 1 by omega) 10
    have hbad : 32 ≤ (1:ℕ)^10 := hb.trans (hby.trans ht)
    norm_num at hbad
  have hy₀ : 0 < y := by omega
  have hJprod : J*(y+1) ≤ b := Nat.div_mul_le_self _ _
  have hycube : y+1 ≤ y^3 := calc
    _ ≤ 2*y := by omega
    _ ≤ y^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hy
    _ ≤ _ := Nat.pow_le_pow_right hy₀ (by decide)
  have hyJ : y ≤ J := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos y)).mpr
    calc
      _ ≤ y*y^3 := Nat.mul_le_mul_left y hycube
      _ = y^4 := (pow_succ' y 3).symm
      _ ≤ _ := hyb
  have hJ₀ : 0 < J := hy₀.trans_le hyJ
  have hmod : b % (y+1) ≤ J := (Nat.lt_succ_iff.mp (Nat.mod_lt b (Nat.succ_pos y))).trans hyJ
  have hmul : J*y ≤ b := (Nat.mul_le_mul_left J (Nat.le_succ y)).trans hJprod
  have htenth : J^10 ≤ b^9 := by
    have h : b*J^10 ≤ b*b^9 := calc
      _ ≤ y^10*J^10 := Nat.mul_le_mul_right _ hby
      _ = (J*y)^10 := by rw [mul_pow, mul_comm (J^10)]
      _ ≤ b^10 := Nat.pow_le_pow_left hmul _
      _ = b*b^9 := pow_succ' b 9
    exact Nat.le_of_mul_le_mul_left h (by omega)
  calc
    _ ≤ (C K*lam*J)^20 := Nat.pow_le_pow_left (exponent_bound hJ₀ hmod) _
    _ = (C K*lam)^20*(J^10)^2 := by rw [mul_pow, ← pow_mul]
    _ ≤ b*(b^9)^2 := Nat.mul_le_mul hC (Nat.pow_le_pow_left htenth _)
    _ = _ := by rw [← pow_mul]; exact (pow_succ' b 18).symm

end FiveCycle.RareSmall
end

/- Upstream section RareSupply. -/
section
open scoped BigOperators Classical

namespace FiveCycle.RareSupply

open Filter FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.SignalPhase FiveCycle.ArcTask
open FiveCycle.ArcGrid FiveCycle.PairTags FiveCycle.SignalBound

set_option maxHeartbeats 850000 in
theorem eventual {s d K : ℕ} (hs : 100 ≤ s) (hd : 0 < d) (hK : 1 ≤ K) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (I : Finset ℕ) (P : ℕ → Finset ℕ),
      Family K (bits s n) I P → ∀ y, (tags I P y).Nonempty →
      ∀ V, 2^(bits s n/d) ≤ V →
      ∀ (G q : ℕ) [NeZero G] [NeZero q] (r : ℤ) (z : ZMod q),
      let b := bits s n
      (rare b (freq (degree b)) (short G r (period b) (2^y) (tags I P y) z)).card ^ D ≤ V := by
  have ht := StairExchange.grows hs
  filter_upwards [ht.eventually (RareLimit.eventual (RareSmall.C K) 20),
    ht.eventually (eventually_ge_atTop ((D*d)^20+32)),
    ht.eventually (BandGrid.grows K (K+2244))] with n he hb hg
  intro I P h y ha V hv G q hG hq r z b
  have hl : 32 ≤ bits s n := by omega
  obtain ⟨hl₁,hl₂⟩ := RareDyad.bounds hl hK hg h ha
  exact RareLimit.size hd (by omega : (D*d)^20 ≤ bits s n)
    (RareSmall.bound hl hl₁ hl₂ he) (RareDyad.count hl hK hg h r z) hv

end FiveCycle.RareSupply
end

/- Upstream section GramParameters. -/
section
open Filter

namespace FiveCycle.GramParameters

set_option maxHeartbeats 850000 in
private theorem period (D : ℕ) (hD : 0 < D) :
    ∀ᶠ b : ℕ in atTop, ArcTask.period b ≤ 2^(b/D) := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp (SieveDyadic.dominates (↑(200*D:ℕ):ℝ) 1)
  filter_upwards [eventually_ge_atTop (max 1 t * D)] with b hb
  let w := b/D
  have hw : max 1 t ≤ w := (Nat.le_div_iff_mul_le hD).mpr hb
  have hw₁ : 1 ≤ w := (le_max_left _ _).trans hw
  have htw : t ≤ w := (le_max_right _ _).trans hw
  have hr := Nat.mod_lt b hD
  have he : b % D + D*w = b := Nat.mod_add_div b D
  have hbw : b+1 ≤ D*(w+1) := by
    rw [mul_add, mul_one]
    omega
  have hcap : (200*D)*w ≤ (2:ℕ)^w := by
    have hc := ht w htw
    rw [pow_one] at hc
    exact_mod_cast hc
  change ArcTask.period b ≤ (2:ℕ)^w
  calc
    _ ≤ 100*(D*(w+1)) := Nat.mul_le_mul_left _ hbw
    _ ≤ 100*(D*(2*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (200*D)*w := by ring
    _ ≤ _ := hcap

set_option maxHeartbeats 850000 in
private theorem degree : ∀ᶠ b : ℕ in atTop, 2*ArcTask.degree b ≤ 2^(2*b) := by
  filter_upwards [eventually_ge_atTop (1:ℕ), SieveDyadic.dominates 400 289] with b hb hcb
  have hcb' : 400*b^289 ≤ (2:ℕ)^b := by exact_mod_cast hcb
  have hcap : 200*(b+1)*b^288 ≤ 400*b^289 := calc
    _ ≤ 200*(2*b)*b^288 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show b+1 ≤ 2*b by omega))
    _ = _ := by rw [pow_succ b 288]; ring
  calc
    2*ArcTask.degree b = (200*(b+1)*b^288)*2^b := by
      unfold ArcTask.degree ArcTask.period
      ring
    _ ≤ (400*b^289)*2^b := Nat.mul_le_mul_right _ hcap
    _ ≤ 2^b*2^b := Nat.mul_le_mul_right _ hcb'
    _ = 2^(2*b) := by rw [← pow_add, two_mul]

set_option maxHeartbeats 850000 in
theorem eventual {d : ℕ} (hd : 8 ≤ d) :
    ∀ᶠ b : ℕ in atTop,
      let j := 3*d
      let P := ArcTask.period b
      let Q : ℕ := 2^(b/(32*j*d))
      64 ≤ Q ∧ P ≤ Q ∧ 2*j.factorial ≤ Q ∧ 4^(2*2^j) ≤ Q ∧
        2*ArcTask.degree b ≤ 2^(2*b) ∧
        ∀ V : ℕ, 2^(b/d) ≤ V → Q^(32*j) ≤ V ∧ 2^(2*b) ≤ V^j := by
  let j := 3*d
  let D := 32*j*d
  let M := 6 + 2*j.factorial + 2*(2*2^j)
  have hd₀ : 0 < d := by omega
  have hD : 0 < D := by dsimp [D, j]; positivity
  filter_upwards [period D hD, degree, eventually_ge_atTop (M*D), eventually_ge_atTop (2*d)]
    with b hbP hbdeg hbM hbD
  let w := b/D
  let Q : ℕ := 2^w
  change 64 ≤ Q ∧ ArcTask.period b ≤ Q ∧ 2*j.factorial ≤ Q ∧ 4^(2*2^j) ≤ Q ∧
    2*ArcTask.degree b ≤ 2^(2*b) ∧
    ∀ V : ℕ, 2^(b/d) ≤ V → Q^(32*j) ≤ V ∧ 2^(2*b) ≤ V^j
  have hw : M ≤ w := (Nat.le_div_iff_mul_le hD).mpr hbM
  have h64 : 64 ≤ Q := by
    change (2:ℕ)^6 ≤ 2^w
    exact Nat.pow_le_pow_right (by decide) (by unfold M at hw; omega)
  have hf : 2*j.factorial ≤ Q :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold M at hw; omega))
  have h4 : 4^(2*2^j) ≤ Q := calc
    _ = (2:ℕ)^(2*(2*2^j)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold M at hw; omega)
  refine ⟨h64, hbP, hf, h4, hbdeg, ?_⟩
  intro V hV
  have hleft : w*(32*j) ≤ b/d := by
    apply (Nat.le_div_iff_mul_le hd₀).mpr
    rw [mul_assoc]
    exact Nat.div_mul_le_self b D
  have hq : 2 ≤ b/d := (Nat.le_div_iff_mul_le hd₀).mpr hbD
  have hblock : b < (b/d+1)*d := (Nat.div_lt_iff_lt_mul hd₀).mp (Nat.lt_succ_self _)
  have hright : 2*b ≤ (b/d)*j := calc
    _ ≤ 2*((b/d+1)*d) := Nat.mul_le_mul_left _ hblock.le
    _ = (2*(b/d+1))*d := by ring
    _ ≤ (3*(b/d))*d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by dsimp [j]; ring
  constructor
  · calc
      Q^(32*j) = (2:ℕ)^(w*(32*j)) := (pow_mul _ _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) hleft).trans hV
  · calc
      (2:ℕ)^(2*b) ≤ 2^((b/d)*j) := Nat.pow_le_pow_right (by decide) hright
      _ = ((2:ℕ)^(b/d))^j := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left hV _

end FiveCycle.GramParameters
end

/- Upstream section GramStep. -/
section
namespace FiveCycle.GramStep

set_option maxHeartbeats 850000 in
noncomputable def a (t : ℝ) : ℂ := (ArcNode.e t-1)⁻¹

set_option maxHeartbeats 850000 in
theorem distance {t : ℝ} (ht : |t| ≤ 1/2) : 4*|t| ≤ ‖ArcNode.e t-1‖ := by
  have he : ArcNode.e t = Complex.exp (Complex.I * (↑(2*Real.pi*t:ℝ):ℂ)) := by
    unfold ArcNode.e
    congr 1
    push_cast
    ring
  have hk : |2*Real.pi*t/2| = Real.pi*|t| := by
    rw [show 2*Real.pi*t/2 = Real.pi*t by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hpi : |2*Real.pi*t/2| ≤ Real.pi/2 := by
    rw [hk, show Real.pi/2 = Real.pi*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  have hs : 2*|t| ≤ |Real.sin (2*Real.pi*t/2)| := calc
    _ = 2/Real.pi * |2*Real.pi*t/2| := by
      rw [hk, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin hpi
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = 2*(2*|t|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

set_option maxHeartbeats 850000 in
private theorem lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) : 4*t ≤ ‖ArcNode.e t-1‖ := by
  have hh : |t| ≤ 1/2 := by simpa only [abs_of_pos ht] using ht'
  simpa only [abs_of_pos ht] using distance hh

set_option maxHeartbeats 850000 in
theorem norm_a {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) : ‖a t‖ ≤ 1/(4*t) := by
  simpa only [a, norm_inv, one_div] using
    one_div_le_one_div_of_le (mul_pos (by norm_num) ht) (lower ht ht')

set_option maxHeartbeats 850000 in
theorem difference {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1/2) :
    ‖a t-a s‖ ≤ 1/(2*t) - 1/(2*s) := by
  have hs₀ := ht.trans_le hts
  have ht' := hts.trans hs
  have hz : ArcNode.e t-1 ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (by norm_num) ht).trans_le (lower ht ht'))
  have hz' : ArcNode.e s-1 ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (by norm_num) hs₀).trans_le (lower hs₀ hs))
  have he : a t-a s = a t*(ArcNode.e s-ArcNode.e t)*a s := by
    unfold a
    field_simp [hz, hz']
    ring
  have hphase : ‖ArcNode.e s-ArcNode.e t‖ ≤ 8*(s-t) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hts)] using ArcLipschitz.phase s t
  have hphase₀ : 0 ≤ 8*(s-t) := mul_nonneg (by norm_num) (sub_nonneg.mpr hts)
  rw [he, norm_mul, norm_mul]
  calc
    _ ≤ (1/(4*t))*(8*(s-t))*(1/(4*s)) :=
      mul_le_mul (mul_le_mul (norm_a ht ht') hphase (norm_nonneg _) (by positivity))
        (norm_a hs₀ hs) (norm_nonneg _) (mul_nonneg (by positivity) hphase₀)
    _ = _ := by
      field_simp [ht.ne', hs₀.ne']
      ring

end FiveCycle.GramStep
end

/- Upstream section GramTelescoping. -/
section
open scoped BigOperators

namespace FiveCycle.GramTelescoping

set_option maxHeartbeats 850000 in
private theorem residual {A B : ℕ} (hAB : A+1 ≤ B) (z w : ℕ → ℂ) (v : ℕ → ℝ)
    (hz : ∀ n ∈ Finset.Ioc A B, ‖z n‖ ≤ 1)
    (hstep : ∀ n ∈ Finset.Ioc A B, z n = (z (n+1)-z n)*w n)
    (hvar : ∀ n ∈ Finset.Ioc A B, n < B → ‖w n-w (n+1)‖ ≤ v (n+1)-v n) :
    ‖(∑ n ∈ Finset.Ioc A B, z n) - z (B+1)*w B + z (A+1)*w (A+1)‖ ≤ v B - v (A+1) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    have hset : Finset.Ioc A (A+1) = {A+1} := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hset, Finset.sum_singleton]
    have hzero : z (A+1) - z (A+1+1)*w (A+1) + z (A+1)*w (A+1) = 0 := by
      linear_combination hstep (A+1) (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, le_rfl⟩)
    simp [hzero]
  | succ B hAB ih =>
    have hsub : Finset.Ioc A B ⊆ Finset.Ioc A (B+1) := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
      exact Finset.mem_Ioc.mpr ⟨hlo, hhi.trans (Nat.le_succ _)⟩
    have hlast : B+1 ∈ Finset.Ioc A (B+1) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
    have hprev : B ∈ Finset.Ioc A (B+1) := Finset.mem_Ioc.mpr ⟨by omega, Nat.le_succ _⟩
    have hi := ih (fun n hn => hz n (hsub hn)) (fun n hn => hstep n (hsub hn))
      (fun n hn hlt => hvar n (hsub hn) (hlt.trans (Nat.lt_succ_self _)))
    have hd : ‖z (B+1)*(w B-w (B+1))‖ ≤ v (B+1)-v B := calc
      _ = ‖z (B+1)‖ * ‖w B-w (B+1)‖ := norm_mul _ _
      _ ≤ 1 * ‖w B-w (B+1)‖ := mul_le_mul_of_nonneg_right (hz _ hlast) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hvar B hprev (Nat.lt_succ_self _)
    have he :
        (∑ n ∈ Finset.Ioc A (B+1), z n) - z (B+1+1)*w (B+1) + z (A+1)*w (A+1) =
          ((∑ n ∈ Finset.Ioc A B, z n) - z (B+1)*w B + z (A+1)*w (A+1)) +
            z (B+1)*(w B-w (B+1)) := by
      rw [Finset.sum_Ioc_succ_top (show A ≤ B by omega)]
      linear_combination hstep (B+1) hlast
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hi hd).trans_eq (by ring))

set_option maxHeartbeats 850000 in
theorem bound {A B : ℕ} {δ : ℝ} (z : ℕ → ℂ) (t : ℕ → ℝ) (hδ : 0 < δ)
    (hz : ∀ n ∈ Finset.Ioc A B, ‖z n‖ ≤ 1)
    (hphase : ∀ n ∈ Finset.Ioc A B, z (n+1) = z n * ArcNode.e (t n))
    (ht : ∀ n ∈ Finset.Ioc A B, δ ≤ t n ∧ t n ≤ 1/2)
    (hanti : AntitoneOn t (↑(Finset.Ioc A B) : Set ℕ)) :
    ‖∑ n ∈ Finset.Ioc A B, z n‖ ≤ 2/δ := by
  by_cases hAB : A < B
  · let w (n : ℕ) := GramStep.a (t n)
    let v (n : ℕ) : ℝ := 1/(2*t n)
    have hp (n : ℕ) (hn : n ∈ Finset.Ioc A B) : 0 < t n := hδ.trans_le (ht n hn).1
    have hstep (n : ℕ) (hn : n ∈ Finset.Ioc A B) : z n = (z (n+1)-z n)*w n := by
      have ht₀ := hp n hn
      have hd : 4*t n ≤ ‖ArcNode.e (t n)-1‖ := by
        have hθ : |t n| ≤ 1/2 := by simpa only [abs_of_pos ht₀] using (ht n hn).2
        simpa only [abs_of_pos ht₀] using GramStep.distance hθ
      have hne := norm_pos_iff.mp ((mul_pos (by norm_num) ht₀).trans_le hd)
      calc
        z n = z n*((ArcNode.e (t n)-1)*(ArcNode.e (t n)-1)⁻¹) := by
          rw [mul_inv_cancel₀ hne, mul_one]
        _ = _ := by unfold w GramStep.a; rw [hphase n hn]; ring
    have hvar (n : ℕ) (hn : n ∈ Finset.Ioc A B) (hlt : n < B) :
        ‖w n-w (n+1)‖ ≤ v (n+1)-v n := by
      have hn' : n+1 ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr
        ⟨(Finset.mem_Ioc.mp hn).1.trans (Nat.lt_succ_self _), hlt⟩
      rw [norm_sub_rev]
      exact GramStep.difference (hp _ hn') (hanti hn hn' (Nat.le_succ n)) (ht n hn).2
    have hfirst : A+1 ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self _, hAB⟩
    have hlast : B ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩
    have hz' : ‖z (B+1)‖ ≤ 1 := by
      rw [hphase B hlast, norm_mul, ArcSmooth.norm_e, mul_one]
      exact hz B hlast
    have hEnd (i : ℕ) (hi : ‖z i‖ ≤ 1) (n : ℕ) (hn : n ∈ Finset.Ioc A B) :
        ‖z i*w n‖ ≤ 1/(4*δ) := calc
      _ ≤ 1*‖w n‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
      _ ≤ 1/(4*t n) := by rw [one_mul]; exact GramStep.norm_a (hp n hn) (ht n hn).2
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (ht n hn).1 (by norm_num))
    have hR : v B-v (A+1) ≤ 1/(2*δ) := calc
      _ ≤ v B := sub_le_self _ (by dsimp [v]; have := hp _ hfirst; positivity)
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (ht _ hlast).1 (by norm_num))
    let S := ∑ n ∈ Finset.Ioc A B, z n
    let R := S - z (B+1)*w B + z (A+1)*w (A+1)
    have hR' : ‖R‖ ≤ 1/(2*δ) := (residual hAB z w v hz hstep hvar).trans hR
    change ‖S‖ ≤ _
    calc
      ‖S‖ = ‖R + z (B+1)*w B - z (A+1)*w (A+1)‖ := by
        congr 1
        unfold R
        ring
      _ ≤ ‖R + z (B+1)*w B‖ + ‖z (A+1)*w (A+1)‖ := norm_sub_le _ _
      _ ≤ (‖R‖ + ‖z (B+1)*w B‖) + ‖z (A+1)*w (A+1)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 1/(2*δ) + 1/(4*δ) + 1/(4*δ) := add_le_add (add_le_add hR' (hEnd _ hz' _ hlast)) (hEnd _ (hz _ hfirst) _ hfirst)
      _ = 1/δ := by
        rw [mul_comm (2:ℝ) δ, mul_comm (4:ℝ) δ, div_mul_eq_div_div, div_mul_eq_div_div]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hδ.le
  · have hEmpty : Finset.Ioc A B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hAB ((Finset.mem_Ioc.mp hn).1.trans_le (Finset.mem_Ioc.mp hn).2)
    rw [hEmpty, Finset.sum_empty, norm_zero]
    positivity

end FiveCycle.GramTelescoping
end

/- Upstream section GramLow. -/
section
open scoped BigOperators

namespace FiveCycle.GramLow

set_option maxHeartbeats 850000 in
private theorem log_bounds {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ Real.log (1+1/x) ∧ Real.log (1+1/x) ≤ 1/x := by
  have hp : 0 < 1+1/x := by positivity
  have hq : 0 < x+1 := by positivity
  have hi : (1+1/x)⁻¹ = 1-1/(x+1) := by
    field_simp [hx.ne', hp.ne', hq.ne']
    ring
  have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, hi] at hlow
  have hhi := Real.log_le_sub_one_of_pos hp
  exact ⟨by linarith only [hlow], by linarith only [hhi]⟩

set_option maxHeartbeats 850000 in
theorem bound {u P V : ℕ} (hu : 0 < u) (hp : 2 ≤ P) (hv : u^3 < V) :
    ‖∑ v ∈ Finset.Ioc V (2*V), SignalPhase.rot P V (u:ℤ) v‖ ≤ (V:ℝ)*(6*(P:ℝ)/u) := by
  have hu₃ : u ≤ u^3 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hu (by decide : 1 ≤ 3))
  have huV : (u:ℝ) ≤ V := by exact_mod_cast (hu₃.trans hv.le)
  have hP : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hV : (0:ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have huR : (0:ℝ) < u := by exact_mod_cast hu
  let δ : ℝ := ((u:ℝ)/P) * (1/(3*(V:ℝ)))
  let t (n : ℕ) : ℝ := ((u:ℝ)/P) * Real.log (1+1/(n:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnV (n : ℕ) (hn : n ∈ Finset.Ioc V (2*V)) : (V:ℝ) ≤ n := by
    exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
  have hnp (n : ℕ) (hn : n ∈ Finset.Ioc V (2*V)) : (0:ℝ) < n := hV.trans_le (hnV n hn)
  have hphase (n : ℕ) (hn : n ∈ Finset.Ioc V (2*V)) :
      SignalPhase.rot P V (u:ℤ) (n+1) = SignalPhase.rot P V (u:ℤ) n * ArcNode.e (t n) := by
    have hn₀ := hnp n hn
    have he : (↑(n+1:ℕ):ℝ)/V = ((n:ℝ)/V)*(1+1/(n:ℝ)) := by
      push_cast
      field_simp [hn₀.ne', hV.ne']
    have hlog : Real.log ((↑(n+1:ℕ):ℝ)/V) =
        Real.log ((n:ℝ)/V) + Real.log (1+1/(n:ℝ)) := by
      rw [he, Real.log_mul (by positivity) (by positivity)]
    unfold SignalPhase.rot
    rw [← ArcSmooth.e_add]
    congr 1
    rw [hlog, Int.cast_natCast, add_div, add_mul]
    unfold t
    ring
  have ht (n : ℕ) (hn : n ∈ Finset.Ioc V (2*V)) : δ ≤ t n ∧ t n ≤ 1/2 := by
    have hn₀ := hnp n hn
    have hn' : (n:ℝ)+1 ≤ 3*(V:ℝ) := by
      have hh := (Finset.mem_Ioc.mp hn).2
      have hv₀ : 0 < V := by omega
      exact_mod_cast (show n+1 ≤ 3*V by omega)
    obtain ⟨hloglo, hloghi⟩ := log_bounds hn₀
    constructor
    · exact mul_le_mul_of_nonneg_left
        ((one_div_le_one_div_of_le (by positivity) hn').trans hloglo) (by positivity)
    · calc
        t n ≤ ((u:ℝ)/P)*(1/(n:ℝ)) := mul_le_mul_of_nonneg_left hloghi (by positivity)
        _ ≤ ((V:ℝ)/P)*(1/(V:ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right huV hP.le)
            (one_div_le_one_div_of_le hV (hnV n hn)) (by positivity) (by positivity)
        _ = 1/(P:ℝ) := by field_simp [hP.ne', hV.ne']
        _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hanti : AntitoneOn t (↑(Finset.Ioc V (2*V)) : Set ℕ) := by
    intro i hi j _ hij
    have hi₀ := hnp i hi
    have hh := one_div_le_one_div_of_le hi₀ (show (i:ℝ) ≤ j by exact_mod_cast hij)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (add_le_add le_rfl hh)) (by positivity)
  have hsum := GramTelescoping.bound (SignalPhase.rot P V (u:ℤ)) t hδ
    (fun n _ => (SignalPhase.norm_rot P V (u:ℤ) n).le) hphase ht hanti
  calc
    _ ≤ 2/δ := hsum
    _ = _ := by
      unfold δ
      field_simp [huR.ne', hP.ne', hV.ne']
      ring

end FiveCycle.GramLow
end

/- Upstream section GramRow. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramRow

open FiveCycle.SignalPhase FiveCycle.GramRight FiveCycle.ArcGrid FiveCycle.GramKernel

variable {b P V m : ℕ} {E : Finset ℤ}

set_option maxHeartbeats 850000 in
theorem price (hb : 32 ≤ b) (hp : 2 ≤ P) (hm : 2*m ≤ 2^(2*b)) :
    2 + 12*(P:ℝ)*(1+Real.log (2*m+1:ℕ)) ≤ (P:ℝ)*(b:ℝ)^2 := by
  have hn : 2*m+1 ≤ 2^(2*b+1) := by
    have := (by positivity : 0 < (2:ℕ)^(2*b))
    rw [pow_succ]
    omega
  have hh := Real.log_le_log (by positivity : (0:ℝ) < ↑(2*m+1:ℕ))
    (Nat.cast_le (α := ℝ) |>.mpr hn)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at h2
  have hc := hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)
  push_cast at hc
  have hbr : (32:ℝ) ≤ b := by exact_mod_cast hb
  have hpr : (2:ℝ) ≤ P := by exact_mod_cast hp
  have he : 1+12*(1+Real.log (2*m+1:ℕ)) ≤ (b:ℝ)^2 := by push_cast; nlinarith
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg P),hpr]

set_option maxHeartbeats 850000 in
theorem row (hb : 32 ≤ b) (hp : 2 ≤ P) (hm : 2*m ≤ 2^(2*b))
    (hE : E ⊆ freq m)
    (hbig : ∀ u : ℕ, V ≤ u^3 → u ≤ 2*m →
      ‖∑ v ∈ Finset.Ioc V (2*V), rot P V (u:ℤ) v‖ ≤ (V:ℝ)/E.card)
    (k : ℤ) (hk : k ∈ E) :
    (∑ l ∈ E, ‖mat P V k l‖) ≤ (V:ℝ)*P*(b:ℝ)^2 := by
  have hc : 0 < (E.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k,hk⟩)
  have he (l : ℤ) (hl : l ∈ E) : ‖mat P V k l‖ ≤
      ((if l = k then (V:ℝ) else 0) + V/(E.card:ℝ)) +
        ((V:ℝ)*6*P)*(1/((k-l).natAbs:ℝ)) := by
    rw [kernel]
    by_cases hn : l = k
    · subst l
      refine (norm_sum_le _ _).trans ?_
      have hs : (Finset.Ioc V (2*V)).card = V := by rw [Nat.card_Ioc]; omega
      simp only [norm_rot,Finset.sum_const,nsmul_eq_mul,hs,mul_one,if_true]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    rw [if_neg hn,zero_add]
    rcases lt_or_ge ((k-l).natAbs^3) V with h | h
    · refine (GramLow.bound (by omega : 0 < (k-l).natAbs) hp h).trans ?_
      exact (le_of_eq (by ring : (V:ℝ)*(6*(P:ℝ)/((k-l).natAbs:ℝ)) = (V:ℝ)*6*P*(1/((k-l).natAbs:ℝ)))).trans
        (le_add_of_nonneg_left (by positivity))
    · have h₁ := Finset.mem_Icc.mp (hE hk)
      have h₂ := Finset.mem_Icc.mp (hE hl)
      exact (hbig _ h (by omega)).trans (le_add_of_nonneg_right (by positivity))
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq' E k,if_pos hk,
    Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc.ne',← Finset.mul_sum]
  have hw := mul_le_mul_of_nonneg_left (harmonic hE k hk) (by positivity : 0 ≤ (V:ℝ)*6*P)
  linarith only [hw,mul_le_mul_of_nonneg_left (price hb hp hm) (Nat.cast_nonneg V)]

end FiveCycle.GramRow
end

/- Upstream section DiffMean. -/
section
open scoped BigOperators Classical

namespace FiveCycle.DiffMean

open Set

set_option maxHeartbeats 850000 in
structure Envelope (A B a b : ℝ) (g : ℝ → ℝ) : Prop where
  range : ∀ x ∈ Icc A B, a ≤ g x ∧ g x ≤ b
  anti : AntitoneOn g (Icc A B)

set_option maxHeartbeats 850000 in
theorem step {A B C a b h : ℝ} {f g : ℝ → ℝ} (hh : 0 < h) (hc : B+h ≤ C)
    (hf : ∀ x ∈ Icc A C, HasDerivAt f (-g x) x)
    (hg : Envelope A C a b g) :
    Envelope A B (h*a) (h*b) (fun x => f x - f (x+h)) := by
  have h₁ (x : ℝ) (hx : x ∈ Icc A B) : x ∈ Icc A C :=
    ⟨hx.1,by linarith only [hx.2,hh,hc]⟩
  have h₂ (x : ℝ) (hx : x ∈ Icc A B) : x+h ∈ Icc A C :=
    ⟨by linarith only [hx.1,hh],by linarith only [hx.2,hc]⟩
  constructor
  · intro x hx
    have hu : Icc x (x+h) ⊆ Icc A C := Icc_subset_Icc hx.1 (h₂ x hx).2
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f (fun t => -g t)
      (show x < x+h by linarith)
      (fun t ht => (hf t (hu ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hu (Ioo_subset_Icc_self ht)))
    rw [add_sub_cancel_left,eq_div_iff hh.ne'] at he
    obtain ⟨hl,hr⟩ := hg.range c (hu (Ioo_subset_Icc_self hc'))
    constructor
    · linarith only [he,mul_le_mul_of_nonneg_left hl hh.le]
    · linarith only [he,mul_le_mul_of_nonneg_left hr hh.le]
  · have hd (x : ℝ) (hx : x ∈ Icc A B) :
        HasDerivAt (fun t => f t - f (t+h)) (-g x - -g (x+h)) x :=
      (hf x (h₁ x hx)).sub (HasDerivAt.comp_add_const x h (hf (x+h) (h₂ x hx)))
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc A B)
      (f' := fun x => -g x - -g (x+h))
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have ht := interior_subset hx
    exact sub_nonpos.mpr (neg_le_neg (hg.anti (h₁ x ht) (h₂ x ht) (by linarith)))

end FiveCycle.DiffMean
end

/- Upstream section GramLog. -/
section
namespace FiveCycle.GramLog

set_option maxHeartbeats 850000 in
theorem slope (i : ℕ) {x : ℝ} (hx : 0 < x) (P u : ℕ) (hp : 0 < P) :
    HasDerivAt (fun t : ℝ => (i.factorial:ℝ)*u/((P:ℝ)*t^(i+1)))
      (-(((i+1).factorial:ℝ)*u/((P:ℝ)*x^(i+2)))) x := by
  have hpR : (0:ℝ) < P := by exact_mod_cast hp
  have hne : (P:ℝ)*x^(i+1) ≠ 0 := (mul_pos hpR (pow_pos hx _)).ne'
  have hg := (hasDerivAt_pow (i+1) x).const_mul (P:ℝ)
  have hc := hasDerivAt_const x ((i.factorial:ℝ)*(u:ℝ))
  have hd := hc.fun_div hg hne
  have he :
      ((0:ℝ)*((P:ℝ)*x^(i+1)) - (i.factorial:ℝ)*u*((P:ℝ)*(↑(i+1:ℕ)*x^(i+1-1)))) /
          ((P:ℝ)*x^(i+1))^2 = -(((i+1).factorial:ℝ)*u/((P:ℝ)*x^(i+2))) := by
    simp only [zero_mul, zero_sub, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    rw [pow_succ x (i+1), pow_succ x i]
    field_simp [hx.ne', hpR.ne']
  simpa only [he] using hd

set_option maxHeartbeats 850000 in
theorem first {x : ℝ} (hx : 0 < x) {P V : ℕ} (hp : 0 < P) (hv : 0 < V) (u : ℕ) :
    HasDerivAt (fun t : ℝ => Real.log (t/V)/P*u)
      (((0:ℕ).factorial:ℝ)*u/((P:ℝ)*x^(0+1))) x := by
  have hpR : (0:ℝ) < P := by exact_mod_cast hp
  have hvR : (0:ℝ) < V := by exact_mod_cast hv
  have hg := (hasDerivAt_id' x).div_const (V:ℝ)
  have hh := (((hg.log (div_pos hx hvR).ne').div_const (P:ℝ)).mul_const (u:ℝ))
  have he : (1/(V:ℝ))/(x/(V:ℝ))/(P:ℝ)*(u:ℝ) =
      (((0:ℕ).factorial:ℝ)*u/((P:ℝ)*x^(0+1))) := by
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, one_mul]
    rw [div_div_div_cancel_right₀ hvR.ne']
    field_simp [hpR.ne', hx.ne']
  simpa only [he] using hh

set_option maxHeartbeats 850000 in
theorem envelope {V P : ℕ} (hv : 0 < V) (hp : 0 < P) (u j : ℕ) :
    DiffMean.Envelope (V:ℝ) ((↑(2*V:ℕ):ℝ)+1)
      ((j.factorial:ℝ)*u/((P:ℝ)*(3*(V:ℝ))^(j+1)))
      ((j.factorial:ℝ)*u/((P:ℝ)*(V:ℝ)^(j+1)))
      (fun t : ℝ => (j.factorial:ℝ)*u/((P:ℝ)*t^(j+1))) := by
  have hpR : (0:ℝ) < P := by exact_mod_cast hp
  have hvR : (0:ℝ) < V := by exact_mod_cast hv
  have hv₁ : (1:ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V from hv)
  constructor
  · intro x hx
    have hx₀ : 0 < x := hvR.trans_le hx.1
    have hxmax : x ≤ 3*(V:ℝ) := by
      have hh := hx.2
      push_cast at hh
      linarith only [hh, hv₁]
    constructor
    · exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpR (pow_pos hx₀ _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hxmax _) hpR.le)
    · exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpR (pow_pos hvR _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvR.le hx.1 _) hpR.le)
  · intro x hx y _ hxy
    have hx₀ : 0 < x := hvR.trans_le hx.1
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpR (pow_pos hx₀ _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hxy _) hpR.le)

end FiveCycle.GramLog
end

/- Upstream section DiffChain. -/
section
open scoped BigOperators Classical

namespace FiveCycle.DiffChain

open FiveCycle.DiffMean FiveCycle.ArcNode FiveCycle.ArcSmooth

set_option maxHeartbeats 850000 in
structure Chain (V B r : ℕ) (a b : ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) : Prop where
  first : ∀ x ∈ Set.Icc (V:ℝ) ((B:ℝ)+1), HasDerivAt f (g 0 x) x
  more : ∀ i < r, ∀ x ∈ Set.Icc (V:ℝ) ((B:ℝ)+1), HasDerivAt (g i) (-g (i+1) x) x
  last : Envelope V ((B:ℝ)+1) a b (g r)

variable {V B r h : ℕ} {a b : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

set_option maxHeartbeats 850000 in
theorem shift (hc : Chain V B (r+1) a b f g) (hh : 0 < h) (hb : h ≤ B) :
    Chain V (B-h) r (h*a) (h*b) (fun x => f x - f (x+h))
      (fun i x => g i x - g i (x+h)) := by
  have he : (↑(B-h:ℕ):ℝ)+1+h ≤ (B:ℝ)+1 := by rw [Nat.cast_sub hb]; linarith
  have ht (x : ℝ) (hx : x ∈ Set.Icc (V:ℝ) (↑(B-h:ℕ)+1)) :
      x ∈ Set.Icc (V:ℝ) ((B:ℝ)+1) ∧ x+h ∈ Set.Icc (V:ℝ) ((B:ℝ)+1) := by
    have hh' := Nat.cast_nonneg (α := ℝ) h
    obtain ⟨hl,hu⟩ := hx
    exact ⟨⟨hl, by linarith⟩,⟨by linarith, by linarith⟩⟩
  constructor
  · intro x hx
    exact (hc.first x (ht x hx).1).sub
      (HasDerivAt.comp_add_const x h (hc.first (x+h) (ht x hx).2))
  · intro i hi x hx
    have hp := hc.more i (by omega)
    rw [show -(g (i+1) x - g (i+1) (x+h)) = -g (i+1) x - -g (i+1) (x+h) by ring]
    exact (hp x (ht x hx).1).sub
      (HasDerivAt.comp_add_const x h (hp (x+h) (ht x hx).2))
  · exact DiffMean.step (Nat.cast_pos.mpr hh) he (hc.more r (by omega)) hc.last

set_option maxHeartbeats 850000 in
theorem base (hc : Chain V B 0 a b f g) (ha : 0 < a) (hb : b ≤ 1/2) :
    ‖∑ n ∈ Finset.Ioc V B, e (f n)‖ ≤ 2/a := by
  have hstep : Envelope (V:ℝ) B a b (fun x => f (x+1)-f x) := by
    have hs := DiffMean.step (f := fun t => -f t) (h := 1) zero_lt_one
      (le_refl ((B:ℝ)+1)) (fun x hx => (hc.first x hx).neg) hc.last
    simpa only [one_mul,neg_sub_neg] using hs
  have hm (n : ℕ) (hn : n ∈ Finset.Ioc V B) : (n:ℝ) ∈ Set.Icc (V:ℝ) B :=
    ⟨Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le,Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2⟩
  refine GramTelescoping.bound (fun n => e (f n)) (fun n => f ((n:ℝ)+1)-f n)
    ha (fun _ _ => (norm_e _).le) ?_ ?_ ?_
  · intro n _
    rw [← e_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  · intro n hn
    obtain ⟨h₁,h₂⟩ := hstep.range n (hm n hn)
    exact ⟨h₁,h₂.trans hb⟩
  · intro i hi k hk hik
    exact hstep.anti (hm i hi) (hm k hk) (Nat.cast_le.mpr hik)

end FiveCycle.DiffChain
end

/- Upstream section DiffIterate. -/
section
open scoped BigOperators Classical

namespace FiveCycle.DiffIterate

open FiveCycle.DiffChain FiveCycle.ArcNode

set_option maxHeartbeats 280000 in
theorem bound {V B Q L S r : ℕ} {a b t : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hB : B ≤ 2*V) (hq : 0 < Q) (hs : 0 < S) (hl : Q*S ≤ L) (hv : L ≤ V)
    (ht : 1 ≤ t) (htq : t^(2^r) ≤ (Q:ℝ))
    (ha : 0 < a) (hb : 0 ≤ b) (hlo : 2*(Q:ℝ) ≤ V*((S:ℝ)^r*a))
    (hhi : 2*((L:ℝ)^r*b) ≤ 1) (hc : Chain V B r a b f g) :
    ‖∑ n ∈ Finset.Ioc V B, e (f n)‖ ≤ (V:ℝ)*(4/t) := by
  induction r generalizing B a b t f g with
  | zero =>
    simp only [pow_zero,pow_one,one_mul] at hlo hhi htq
    have hp : 0 < t := by linarith
    refine (base hc ha (by linarith)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ ha hp).mpr (by linarith only [hlo, htq, Nat.cast_nonneg (α := ℝ) Q])
  | succ r ih =>
    have hp : 0 < t := by linarith
    have ht' : 1 ≤ t^2 := one_le_pow₀ ht
    have htq' : (t^2)^(2^r) ≤ (Q:ℝ) := by
      rw [← pow_mul,← pow_succ']
      exact htq
    have h2 := (le_self_pow₀ ht' (by positivity : 2^r ≠ 0)).trans htq'
    refine DiffShift.bound (fun n => f n) (R := 4/t^2) hB hq hl hv (by positivity) ?_
      (by positivity) (by apply le_of_eq; ring) ?_
    · rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < t^2)]
      linarith only [h2, Nat.cast_nonneg (α := ℝ) Q]
    intro h hS hL
    by_cases hlt : h ≤ B
    · have h₁ : 0 < (h:ℝ) := Nat.cast_pos.mpr (hs.trans_le hS)
      have hd := shift hc (hs.trans_le hS) hlt
      suffices hh : ‖∑ n ∈ Finset.Ioc V (B-h), e (f n - f ((n:ℝ)+h))‖ ≤ (V:ℝ)*(4/t^2) by
        simpa only [Nat.cast_add] using hh
      refine ih (B := B-h) (a := h*a) (b := h*b) (t := t^2)
        (f := fun x => f x - f (x+h)) (g := fun i x => g i x - g i (x+h))
        ((Nat.sub_le B h).trans hB) ht' htq' (mul_pos h₁ ha)
        (mul_nonneg h₁.le hb) ?_ ?_ hd
      · refine hlo.trans ?_
        rw [pow_succ,mul_assoc ((S:ℝ)^r)]
        gcongr
      · refine le_trans ?_ hhi
        rw [pow_succ,mul_assoc ((L:ℝ)^r)]
        gcongr
    have hempty : Finset.Ioc V (B-h) = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by
        obtain ⟨_,_⟩ := Finset.mem_Ioc.mp hn
        omega
    rw [hempty,Finset.sum_empty,norm_zero]
    positivity

end FiveCycle.DiffIterate
end

/- Upstream section GramScales. -/
section
namespace FiveCycle.GramScales

set_option maxHeartbeats 850000 in
private theorem scale {j Q P : ℕ} (hj : 2 ≤ j) (hq : 64 ≤ Q) (hpq : P ≤ Q) :
    (2*Q*P*3^(j+1))*(4*Q)^j ≤ Q^(4*j) := by
  have hQ3 : 6*Q*P ≤ Q^3 := calc
    _ ≤ Q*Q*Q := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hpq
    _ = _ := by ring
  have hQ2 : 12*Q ≤ Q^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ = (6*Q*P)*(12*Q)^j := by
      simp only [pow_succ 3 j, show 12*Q = 3*(4*Q) by ring, mul_pow]
      ring
    _ ≤ Q^3*(Q^2)^j := Nat.mul_le_mul hQ3 (Nat.pow_le_pow_left hQ2 _)
    _ = Q^(3+2*j) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

set_option maxHeartbeats 850000 in
theorem lower {j Q P V L u : ℕ} (hj : 2 ≤ j) (hq : 64 ≤ Q) (hpq : P ≤ Q)
    (hL : Q ≤ L) (hl : V^j*Q^(4*j) < u*(2*L)^j) :
    2*Q*(P*(3*V)^(j+1)) ≤ V*((L/Q)^j*(j.factorial*u)) := by
  let S := L/Q
  have hQ₀ : 0 < Q := by omega
  have hS : 0 < S := Nat.div_pos hL hQ₀
  have hQle : Q ≤ Q*S := Nat.le_mul_of_pos_right _ hS
  have hmod := Nat.mod_lt L hQ₀
  have hdiv := Nat.mod_add_div L Q
  change L % Q + Q*S = L at hdiv
  have hLS : L ≤ 2*(Q*S) := by omega
  have hLS' : 2*L ≤ (4*Q)*S :=
    (Nat.mul_le_mul_left 2 hLS).trans_eq (by ring)
  have hc : 2*Q*P*3^(j+1)*V^j ≤ S^j*u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (4*Q)^j from Nat.pow_pos (by omega))
    calc
      _ = ((2*Q*P*3^(j+1))*(4*Q)^j)*V^j := by ring
      _ ≤ Q^(4*j)*V^j := Nat.mul_le_mul_right _ (scale hj hq hpq)
      _ = V^j*Q^(4*j) := mul_comm _ _
      _ ≤ u*(2*L)^j := hl.le
      _ ≤ u*((4*Q)*S)^j := Nat.mul_le_mul_left u (Nat.pow_le_pow_left hLS' _)
      _ = _ := by rw [mul_pow]; ring
  calc
    _ = V*(2*Q*P*3^(j+1)*V^j) := by
      rw [mul_pow, pow_succ V j]
      ring
    _ ≤ V*(S^j*u) := Nat.mul_le_mul_left _ hc
    _ ≤ _ := Nat.mul_le_mul_left V (Nat.mul_le_mul_left (S^j)
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)))

set_option maxHeartbeats 850000 in
theorem upper {j Q P V L u : ℕ} (hj : 2 ≤ j) (hq : 0 < Q) (hp : 0 < P)
    (hjq : 2*j.factorial ≤ Q) (hV : Q^(32*j) ≤ V) (hu : u*L^j ≤ V^j*Q^(4*j)) :
    2*(L^j*(j.factorial*u)) ≤ P*V^(j+1) := by
  have he : 4*j+1 ≤ 32*j := by omega
  have hpower : Q^(4*j+1) ≤ V := (Nat.pow_le_pow_right hq he).trans hV
  calc
    _ = (2*j.factorial)*(u*L^j) := by ring
    _ ≤ Q*(V^j*Q^(4*j)) := Nat.mul_le_mul hjq hu
    _ = V^j*Q^(4*j+1) := by rw [pow_succ]; ring
    _ ≤ V^j*V := Nat.mul_le_mul_left _ hpower
    _ = V^(j+1) := (pow_succ V j).symm
    _ ≤ _ := Nat.le_mul_of_pos_left _ hp

end FiveCycle.GramScales
end

/- Upstream section GramLength. -/
section
namespace FiveCycle.GramLength

set_option maxHeartbeats 650000 in
theorem exists_length {Q V u j : ℕ} (hj : 2 ≤ j) (hq : 4 ≤ Q)
    (hV : Q^(32*j) ≤ V) (hu : V ≤ u^3) (hu' : u ≤ V^j) :
    ∃ L : ℕ, Q ≤ L ∧ L ≤ V ∧ V^j*Q^(4*j) < u*(2*L)^j ∧ u*L^j ≤ V^j*Q^(4*j) := by
  have hQ : 0 < Q := by omega
  have hQV : Q ≤ V := calc
    Q = Q^1 := (pow_one Q).symm
    _ ≤ Q^(32*j) := Nat.pow_le_pow_right hQ (by omega)
    _ ≤ _ := hV
  have hQpow : Q^(4*j) < u := by
    by_contra hn
    have huQ : u ≤ Q^(4*j) := le_of_not_gt hn
    have hbad : u^3 < V := calc
      _ ≤ (Q^(4*j))^3 := Nat.pow_le_pow_left huQ _
      _ = Q^((4*j)*3) := (pow_mul _ _ _).symm
      _ < Q^(32*j) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ ≤ V := hV
    exact (not_lt_of_ge hu) hbad
  let S := (Finset.Icc Q V).filter (fun L => u*L^j ≤ V^j*Q^(4*j))
  have hQmem : Q ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQV⟩,
      Nat.mul_le_mul hu' (Nat.pow_le_pow_right hQ (by omega))⟩
  let hS : S.Nonempty := ⟨Q, hQmem⟩
  let L := S.max' hS
  have hL : L ∈ S := Finset.max'_mem S hS
  obtain ⟨hLrange, hLcost⟩ := Finset.mem_filter.mp hL
  obtain ⟨hQL, hLV⟩ := Finset.mem_Icc.mp hLrange
  have hLlt : L < V := by
    refine lt_of_le_of_ne hLV ?_
    intro he
    have hV₀ := hQ.trans_le hQV
    have hbad : V^j*Q^(4*j) < u*V^j := by
      rw [mul_comm (V^j) (Q^(4*j))]
      exact Nat.mul_lt_mul_of_pos_right hQpow (Nat.pow_pos hV₀)
    rw [he] at hLcost
    exact (not_lt_of_ge hLcost) hbad
  have hnext : V^j*Q^(4*j) < u*(L+1)^j := by
    apply lt_of_not_ge
    intro hsuc
    have hmem : L+1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hLlt⟩, hsuc⟩
    have hle : L+1 ≤ L := Finset.le_max' S (L+1) hmem
    omega
  exact ⟨L, hQL, hLV, hnext.trans_le
    (Nat.mul_le_mul_left u (Nat.pow_le_pow_left (by omega) _)), hLcost⟩

end FiveCycle.GramLength
end

/- Upstream section GramHigh. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramHigh

open FiveCycle.SignalPhase

set_option maxHeartbeats 850000 in
theorem bound {P V M Q j u : ℕ} (hj : 2 ≤ j) (hq : 64 ≤ Q)
    (hp : 2 ≤ P) (hpq : P ≤ Q) (hjq : 2*j.factorial ≤ Q)
    (hV : Q^(32*j) ≤ V) (hu : V ≤ u^3) (hu' : u ≤ V^j)
    (hm : 0 < M) (hM : (4*M)^(2^j) ≤ Q) :
    ‖∑ v ∈ Finset.Ioc V (2*V), rot P V (u:ℤ) v‖ ≤ (V:ℝ)/M := by
  obtain ⟨L,hL,hLV,hl,hr⟩ := GramLength.exists_length hj (by omega) hV hu hu'
  have hQ : 0 < Q := by omega
  have hP : 0 < P := by omega
  have hv : 0 < V := by omega
  have hU : 0 < u := Nat.pos_of_ne_zero fun hz => by subst u; simp at hu; omega
  have hjf := Nat.factorial_pos j
  let a := (j.factorial:ℝ)*u/((P:ℝ)*(3*(V:ℝ))^(j+1))
  let b := (j.factorial:ℝ)*u/((P:ℝ)*(V:ℝ)^(j+1))
  let f (x : ℝ) := Real.log (x/V)/P*u
  let g (i : ℕ) (x : ℝ) := (i.factorial:ℝ)*u/((P:ℝ)*x^(i+1))
  have hc : DiffChain.Chain V (2*V) j a b f g := by
    refine ⟨fun x hx => GramLog.first ((Nat.cast_pos.mpr hv).trans_le hx.1) hP hv u,
      fun i _ x hx => GramLog.slope i ((Nat.cast_pos.mpr hv).trans_le hx.1) P u hP,
      GramLog.envelope hv hP u j⟩
  have hlo : 2*(Q:ℝ) ≤ V*((↑(L/Q:ℕ):ℝ)^j*a) := by
    unfold a
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast GramScales.lower hj hq hpq hL hl
  have hhi : 2*((L:ℝ)^j*b) ≤ 1 := by
    unfold b
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast GramScales.upper hj hQ hP hjq hV hr

  have he := DiffIterate.bound (t := 4*(M:ℝ)) le_rfl hQ (Nat.div_pos hL hQ)
    (Nat.mul_div_le L Q) hLV (by exact_mod_cast (show 1 ≤ 4*M by omega))
    (by exact_mod_cast hM) (by unfold a; positivity) (by unfold b; positivity) hlo hhi hc
  simp only [rot,Int.cast_natCast]
  exact he.trans_eq (by field_simp)

end FiveCycle.GramHigh
end

/- Upstream section GramSupply. -/
section
open scoped BigOperators Classical

namespace FiveCycle.GramSupply

open Filter FiveCycle.BandFamily FiveCycle.BoxDyadic FiveCycle.SignalPhase FiveCycle.ArcTask
open FiveCycle.ArcGrid FiveCycle.PairTags FiveCycle.SignalBound

set_option maxHeartbeats 850000 in
theorem eventual {s d K : ℕ} (hs : 100 ≤ s) (hd : 8 ≤ d) (hK : 1 ≤ K) :
    ∀ᶠ m : ℕ in atTop, ∀ (I : Finset ℕ) (P : ℕ → Finset ℕ),
      Family K (bits s m) I P → ∀ y, (tags I P y).Nonempty →
      ∀ V : ℕ, 2^(bits s m/d) ≤ V → ∀ T : Finset ℕ, T ⊆ Finset.Ioc V (2*V) →
      ∀ B : ℕ → ℝ, (∀ v ∈ T, |B v| ≤ (bits s m:ℝ)^2) →
      ∀ (G q : ℕ) [NeZero G] [NeZero q] (r : ℤ) (c : ℕ) (z x : ZMod q),
      let b := bits s m
      let E := rare b (freq (degree b)) (short G r (period b) (2^y) (tags I P y) z)
      (∑ k ∈ E, ‖right c (period b) V T B z x k‖^2) ≤ (period b:ℝ)*(b:ℝ)^6 := by
  let j := 3*d
  have hj : 2 ≤ j := by omega
  have hden : 0 < 32*j*d := by
    have : 0 < d := by omega
    unfold j
    positivity
  have ht := StairExchange.grows hs
  filter_upwards [ht.eventually (GramParameters.eventual hd),
    ht.eventually (eventually_ge_atTop 32),RareSupply.eventual hs hden hK (2*2^j)]
    with m hp hb hr
  intro I P hI y hy V hv T hT B hB G q hG hq r c z x b E
  let Q : ℕ := 2^(b/(32*j*d))
  obtain ⟨hQ,hpQ,hjQ,h4,hm,hv'⟩ := hp
  obtain ⟨hvQ,hvj⟩ := hv' V hv
  have he : E.card^(2*2^j) ≤ Q := hr I P hI y hy Q le_rfl G q r z
  have hM : (4*E.card)^(2^j) ≤ Q := by
    have hh : ((4*E.card)^(2^j))^2 ≤ Q^2 := by
      rw [← pow_mul,mul_comm (2^j),mul_pow,pow_two Q]
      exact Nat.mul_le_mul h4 he
    exact le_of_not_gt fun hn => (not_lt_of_ge hh) (Nat.pow_lt_pow_left hn (by decide))
  have hv0 : 0 < V := (by positivity : 0 < (2:ℕ)^(bits s m/d)).trans_le hv
  have hp : 2 ≤ period b := by unfold period; omega
  refine GramRight.bound hv0 hT hB ?_ c z x
  intro k hk
  refine GramRow.row hb hp hm (show E ⊆ freq (degree b) from Finset.filter_subset _ _) ?_ k hk
  intro u hu hu'
  exact GramHigh.bound hj hQ hp hpQ hjQ hvQ hu (hu'.trans (hm.trans hvj))
    (Finset.card_pos.mpr ⟨k,hk⟩) hM

end FiveCycle.GramSupply
end

/- Upstream section SignalPrice. -/
section
namespace FiveCycle.SignalPrice

set_option maxHeartbeats 850000 in
set_option maxRecDepth 8192 in
theorem bound {b X L P m : ℕ} (hb : 32 ≤ b) (hX : X = 2^b)
    (hL : 0 < L) (hXL : X ≤ 4*L) (hP : P = 100*(b+1)) (hm : m = P*X*b^288) :
    2*Real.log (↑(2*X:ℕ):ℝ) ≤ (P:ℝ) ∧
      (2*(m:ℝ)+1 + (P:ℝ)*↑(2*X:ℕ)*(1+Real.log ↑(2*X:ℕ))) *
        (128*(L:ℝ)*(b:ℝ)^12)/(L:ℝ)^2 ≤ (P:ℝ)*6000*(b:ℝ)^300 := by
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hLP : (0:ℝ) < L := by exact_mod_cast hL
  have hL₁ : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from hL)
  have hP₁ : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hPR : (P:ℝ) = 100*((b:ℝ)+1) := by exact_mod_cast hP
  have hmR : (m:ℝ) = (P:ℝ)*(X:ℝ)*(b:ℝ)^288 := by exact_mod_cast hm
  have hXLR : (X:ℝ) ≤ 4*(L:ℝ) := by exact_mod_cast hXL
  have hbpow : (b:ℝ) ≤ (b:ℝ)^288 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hb₁ (by decide : 1 ≤ 288))
  have hlogEq : Real.log (↑(2*X:ℕ):ℝ) = ((b:ℝ)+1)*Real.log 2 := by
    rw [show 2*X = (2:ℕ)^(b+1) by rw [hX, pow_succ'], Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      Nat.cast_add, Nat.cast_one]
  have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at hlog2
  have hlog : Real.log (↑(2*X:ℕ):ℝ) ≤ 2*(b:ℝ) := by
    have ht := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (b:ℝ)+1 by positivity)
    rw [hlogEq]
    linarith only [ht, hb₁]
  constructor
  · linarith only [hlog, hPR, hb₁]
  have hmain : 2*(m:ℝ) ≤ 8*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 := calc
    _ = (2*(P:ℝ)*(b:ℝ)^288)*(X:ℝ) := by rw [hmR]; ring
    _ ≤ (2*(P:ℝ)*(b:ℝ)^288)*(4*(L:ℝ)) := mul_le_mul_of_nonneg_left hXLR (by positivity)
    _ = _ := by ring
  have hone : 1 ≤ (P:ℝ)*(L:ℝ)*(b:ℝ)^288 := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP₁ hL₁) (hb₁.trans hbpow)
  have hlog' : 1 + Real.log (↑(2*X:ℕ):ℝ) ≤ 3*(b:ℝ)^288 := by
    linarith only [hlog, hb₁, hbpow]
  have hcross : (P:ℝ)*↑(2*X:ℕ)*(1+Real.log ↑(2*X:ℕ)) ≤
      24*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 := calc
    _ ≤ (P:ℝ)*↑(2*X:ℕ)*(3*(b:ℝ)^288) := mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = (6*(P:ℝ)*(b:ℝ)^288)*(X:ℝ) := by push_cast; ring
    _ ≤ (6*(P:ℝ)*(b:ℝ)^288)*(4*(L:ℝ)) := mul_le_mul_of_nonneg_left hXLR (by positivity)
    _ = _ := by ring
  have hsum : 2*(m:ℝ)+1 + (P:ℝ)*↑(2*X:ℕ)*(1+Real.log ↑(2*X:ℕ)) ≤
      33*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 := by
    calc
      _ ≤ 8*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 + (P:ℝ)*(L:ℝ)*(b:ℝ)^288 +
          24*(P:ℝ)*(L:ℝ)*(b:ℝ)^288 := add_le_add (add_le_add hmain hone) hcross
      _ = _ := by ring
  calc
    _ ≤ (33*(P:ℝ)*(L:ℝ)*(b:ℝ)^288)*(128*(L:ℝ)*(b:ℝ)^12)/(L:ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by positivity)) (sq_nonneg _)
    _ = (P:ℝ)*4224*(b:ℝ)^300 := by
      field_simp [hLP.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg P)) (by positivity)

end FiveCycle.SignalPrice
end

/- Upstream section SignalOrdinary. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalOrdinary

open FiveCycle.SignalPhase FiveCycle.ArcGrid FiveCycle.ArcData FiveCycle.PairFiber

variable {q : ℕ} [NeZero q] {S T A : Finset ℕ} {D B : ℕ → ℝ} {Y b X W P m : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def coef (S T : Finset ℕ) (D B : ℕ → ℝ) (c : ℕ) (z : ZMod q) (l : ℕ) :=
  (↑(F S T D B 1 l):ℂ) * twist c z (↑(1+l:ℕ))

set_option maxHeartbeats 850000 in
theorem fold (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ X)
    (D B : ℕ → ℝ) (c P W : ℕ) (z : ZMod q) (k : ℤ) :
    long c P W S T D B z k = (∑ l ∈ Finset.Icc 1 X, coef S T D B c z l *
      rot P W k (1+l)) / (W:ℂ) := by
  let g (n : ℕ) := twist c z (n:ZMod q) * rot P W k n
  unfold long
  congr 1
  refine Eq.trans ?_ ((ArcFold.sum D B g h).trans ?_)
  · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by unfold g; ring
  exact Finset.sum_congr rfl fun l _ => by unfold coef g; ring

set_option maxHeartbeats 850000 in
theorem bound (d : Cell b X Y W A S T D B) (hb : 32 ≤ b) (hP : P = 100*(b+1))
    (hm : m = P*X*b^288) (c : ℕ) (z : ZMod q) :
    (∑ k ∈ freq m, ‖long c P W S T D B z k‖^2) ≤ (P:ℝ)*6000*(b:ℝ)^300 := by
  obtain ⟨hl,hh⟩ := SignalPrice.bound hb d.hx d.hl d.hL hP hm
  obtain ⟨R,hr,hst⟩ := d.short
  have he : (∑ l ∈ Finset.Icc 1 X, ‖coef S T D B c z l‖^2) ≤ 128*(W:ℝ)*(b:ℝ)^12 := by
    simp only [coef,twist,norm_mul,ArcOrtho.norm_char,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rcases hst with hs|ht
    · exact ArcWeight.mass d.hb d.hx d.hL hs d.hd hr
    simp_rw [PairFiber.swap S T D B 1]
    exact ArcWeight.mass d.hb d.hx d.hL ht (fun v hv u hu => by rw [mul_comm]; exact d.hd u hu v hv) hr
  have hn : 0 < X := by rw [d.hx]; positivity
  have hp : 0 < P := by omega
  have hw := d.hl
  have hm' := SignalMean.bound (n := fun l => 1+l) (E := Finset.Icc 1 X)
    d.hl hp hl (fun l h => by have := Finset.mem_Icc.mp h; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    (fun _ _ _ _ h => Nat.add_left_cancel h) m (coef S T D B c z)
  have hlo : 0 ≤ Real.log (↑(2*X:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*X by omega))
  simp only [fold d.hu,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div]
  exact (div_le_div_of_nonneg_right (hm'.trans (mul_le_mul_of_nonneg_left he
    (by positivity))) (sq_nonneg _)).trans hh

end FiveCycle.SignalOrdinary
end

/- Upstream section SignalFactor. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SignalFactor

open FiveCycle.SignalPhase FiveCycle.ArcSpectrum FiveCycle.ArcBox FiveCycle.ArcNode

variable {q G : ℕ} [NeZero q] [NeZero G]
  {A S T : Finset ℕ} {Y H V W : ℕ}

set_option maxHeartbeats 850000 in
theorem split_long (hH : 0 < H) (hV : 0 < V)
    (huv : ∀ u ∈ S, ∀ v ∈ T, 0 < u*v) (c P : ℕ) (D B : ℕ → ℝ)
    (z : ZMod q) (k : ℤ) :
    long c P (H*V) S T D B z k =
      ∑ x : ZMod q, left P H S D x k * right c P V T B z x k := by
  let f (u : ℕ) := (D u:ℂ) * rot P H k u
  let g (x : ZMod q) := ∑ v ∈ T, (B v:ℂ) * twist c z (x*v) * rot P V k v
  have he : long c P (H*V) S T D B z k =
      (∑ u ∈ S, f u * g u) / (↑(H*V:ℕ):ℂ) := by
    unfold long
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    unfold g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hu' : 0 < u := Nat.pos_of_ne_zero fun ht => by have := huv u hu v hv; simp [ht] at this
    have hv' : 0 < v := Nat.pos_of_ne_zero fun ht => by have := huv u hu v hv; simp [ht] at this
    rw [SignalPhase.mul hH hV hu' hv',Complex.ofReal_mul,Nat.cast_mul]
    unfold f
    ring
  rw [he,classify,Finset.sum_div,Nat.cast_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [left,right,div_mul_div_comm]

set_option maxHeartbeats 850000 in
theorem split_all (hY : 0 < Y) (hW : 0 < W) (ha : ∀ a ∈ A, 0 < a)
    (huv : ∀ u ∈ S, ∀ v ∈ T, 0 < u*v) (c P : ℕ) (r k : ℤ) (D B : ℕ → ℝ) :
    signal P (box A S T) (coeff G q c r D B) (logPt Y W) k / ((Y:ℂ) * W) =
      ∑ z : ZMod q, short G r P Y A z k * long c P W S T D B z k := by
  let f (a : ℕ) := peak G r a * rot P Y k a
  let g (z : ZMod q) :=
    ∑ u ∈ S, ∑ v ∈ T, (↑(D u * B v):ℂ) * twist c z (↑(u*v:ℕ)) * rot P W k (u*v)
  have he : signal P (box A S T) (coeff G q c r D B) (logPt Y W) k =
      ∑ a ∈ A, f a * g a := by
    simp only [signal,box,Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha' => ?_
    unfold g
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have ht : (c:ZMod q) * (val (a,u,v):ZMod q) =
        (c:ZMod q)*a*((↑(u*v:ℕ):ZMod q)-1) := by
      simp only [val,num,base,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
      ring
    have hz : e (logPt Y W (a,u,v) / P * k) = rot P Y k a * rot P W k (u*v) := by
      rw [← SignalPhase.mul hY hW (ha a ha') (huv u hu v hv)]
      simp only [rot,logPt,num,base,Nat.cast_mul]
    rw [hz,coeff,ht]
    simp only [wt,f,peak,twist]
    ring
  rw [he,classify,Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ => by rw [short,long,div_mul_div_comm]

end FiveCycle.SignalFactor
end
