import Conjectures.ArxivProblems.HoweRigidTwo.Band17A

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


/- Upstream section MarkTail. -/
section
open scoped BigOperators

namespace RigidTwo.MarkTail

theorem bound {S : Finset ℕ} {a : ℕ} (ha : 1 ≤ a) (hS : ∀ p ∈ S, a < p) :
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ)^2) ≤ 1 / (a : ℝ) := by
  have hw (p : ℕ) (hp : p ∈ S) (_ : (1 : ℝ) / (p : ℝ) ≠ 0) :
      a < p ∧ |(1 : ℝ) / (p : ℝ)| ≤ 1 / (p : ℝ) := by
    refine ⟨hS p hp, ?_⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ))]
  have hh := SieveWindowNorm.bound S (fun p => (1 : ℝ) / (p : ℝ)) a ha 1 hw
  simpa only [div_pow, one_pow] using hh

end RigidTwo.MarkTail
end

/- Upstream section PairCount. -/
section
open scoped BigOperators

namespace RigidTwo.PairCount

set_option maxHeartbeats 650000 in
private theorem multiples {A : Finset ℕ} {M p : ℕ} (hp : 0 < p)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    (A.filter (fun a => p ∣ a)).card ≤ M/p := by
  have hc : (A.filter (fun a => p ∣ a)).card ≤ (Finset.Icc 1 (M/p)).card := by
    apply Finset.card_le_card_of_injOn (fun a => a/p)
    · intro a ha
      obtain ⟨ha', hd⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha0, haM⟩ := hA a ha'
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd ha0 hd) hp, Nat.div_le_div_right haM⟩
    · intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have he' := congrArg (fun x : ℕ => x*p) he
      simpa only [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] using he'
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc

set_option maxHeartbeats 650000 in
theorem bound {A : Finset ℕ} {Y L : ℕ} (hL : 1 ≤ L)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → L < p) :
    (((A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)).card : ℝ) ≤ 4*(Y:ℝ)^2/L := by
  let S := (Finset.Ioc L (2*Y)).filter Nat.Prime
  let F (p : ℕ) := A.filter (fun a => p ∣ a)
  let Bad := (A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)
  change (Bad.card : ℝ) ≤ 4*(Y:ℝ)^2/L
  have hl (p : ℕ) (hp : p ∈ S) : L < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  have hCover : Bad ⊆ S.biUnion (fun p => F p ×ˢ F p) := by
    intro x hx
    obtain ⟨hxx, hnc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxa, hxb⟩ := Finset.mem_product.mp hxx
    obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd
      (show Nat.gcd x.1 x.2 ≠ 1 from hnc)
    have hpa := hd.trans (Nat.gcd_dvd_left _ _)
    have hpb := hd.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨ha0, haY, haL⟩ := hA x.1 hxa
    have hps : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨haL p hprime hpa, (Nat.le_of_dvd ha0 hpa).trans haY⟩, hprime⟩
    exact Finset.mem_biUnion.mpr ⟨p, hps, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hxa, hpa⟩, Finset.mem_filter.mpr ⟨hxb, hpb⟩⟩⟩
  have hCard : Bad.card ≤ ∑ p ∈ S, (F p).card^2 := calc
    Bad.card ≤ (S.biUnion (fun p => F p ×ˢ F p)).card := Finset.card_le_card hCover
    _ ≤ ∑ p ∈ S, (F p ×ˢ F p).card := Finset.card_biUnion_le
    _ = _ := by simp only [Finset.card_product, pow_two]
  have hEach (p : ℕ) (hps : p ∈ S) : ((F p).card : ℝ) ≤ 2*(Y:ℝ)/(p:ℝ) := by
    have hp0 := (hp p hps).pos
    have hm : (F p).card ≤ 2*Y/p := multiples hp0 (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩)
    apply (le_div_iff₀ (Nat.cast_pos.mpr hp0)).mpr
    exact_mod_cast ((Nat.le_div_iff_mul_le hp0).mp hm)
  calc
    _ ≤ ∑ p ∈ S, ((F p).card : ℝ)^2 := by exact_mod_cast hCard
    _ ≤ ∑ p ∈ S, (2*(Y:ℝ)/(p:ℝ))^2 :=
      Finset.sum_le_sum (fun p hps => pow_le_pow_left₀ (Nat.cast_nonneg _) (hEach p hps) 2)
    _ = (4*(Y:ℝ)^2) * ∑ p ∈ S, (1:ℝ)/(p:ℝ)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_pow]
      ring
    _ ≤ (4*(Y:ℝ)^2) * (1/(L:ℝ)) :=
      mul_le_mul_of_nonneg_left (MarkTail.bound hL hl) (by positivity)
    _ = _ := by ring

end RigidTwo.PairCount
end

/- Upstream section PairOverlap. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairOverlap

open RigidTwo.PairFiber

set_option maxHeartbeats 850000 in
def good (A : Finset ℕ) := (A ×ˢ A).filter fun x => x.1.Coprime x.2

set_option maxHeartbeats 850000 in
noncomputable def off (A : Finset ℕ) (J : ℕ) (U : ℕ → ℕ → ℝ) :=
  ∑ x ∈ good A, ∑ l ∈ Finset.Icc 1 J, U x.1 l * U x.2 l

variable {A : Finset ℕ} {Y L J : ℕ} {U : ℕ → ℕ → ℝ} {M : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (hL : 1 ≤ L)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → L < p)
    (hM : 0 ≤ M) (hu : ∀ a ∈ A, (∑ l ∈ Finset.Icc 1 J, (U a l)^2) ≤ M) :
    |(∑ l ∈ Finset.Icc 1 J, (∑ a ∈ A, U a l)^2) - off A J U| ≤ 4*(Y:ℝ)^2/L * M := by
  let V (x : ℕ × ℕ) := ∑ l ∈ Finset.Icc 1 J, U x.1 l * U x.2 l
  let bad := (A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)
  have he : (∑ l ∈ Finset.Icc 1 J, (∑ a ∈ A, U a l)^2) = ∑ x ∈ A ×ˢ A, V x := by
    unfold V
    rw [Finset.sum_comm (s := A ×ˢ A)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sq,Finset.sum_product,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have hx : (∑ x ∈ good A, V x) + (∑ x ∈ bad, V x) = ∑ x ∈ A ×ˢ A, V x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hv (x : ℕ × ℕ) (h : x ∈ bad) : |V x| ≤ M := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    have hh (l : ℕ) : |U x.1 l * U x.2 l| ≤ ((U x.1 l)^2 + (U x.2 l)^2)/2 := by
      exact abs_le.mpr ⟨by linarith only [sq_nonneg (U x.1 l + U x.2 l)],
        by linarith only [sq_nonneg (U x.1 l - U x.2 l)]⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hh l).trans ?_)
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [hu _ ha,hu _ hb]
  rw [he,← hx,show off A J U = ∑ x ∈ good A, V x from rfl,add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (PairCount.bound hL hA) hM

end RigidTwo.PairOverlap
end

/- Upstream section TagDyad. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MasterCrt

namespace RigidTwo.TagDyad

variable {a b z : ℕ}

set_option maxHeartbeats 850000 in
theorem address (ha : 0 < a) (hz : 1 ≤ z) (hu : z < 2^b) (hd : a ∣ z) :
    Nat.log 2 a ∈ Finset.range b ∧ z/a ∈ Finset.Icc 1 (2^b/2^(Nat.log 2 a)) := by
  have hh := Nat.le_of_dvd hz hd
  have hl := Nat.pow_log_le_self 2 ha.ne'
  refine ⟨Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans_lt (hh.trans_lt hu))), Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ha).mpr
      (by simpa using hh),?_⟩⟩
  exact (Nat.div_le_div_right hu.le).trans (Nat.div_le_div_left hl (by positivity))

set_option maxHeartbeats 850000 in
def matchAt (a z y l : ℕ) := Nat.log 2 a = y ∧ a*l = z

set_option maxHeartbeats 850000 in
theorem sum (ha : 0 < a) (hz : 1 ≤ z) (hu : z < 2^b) (G : ℕ → ℝ) :
    (if a ∣ z then G (z/a) else 0) =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), if matchAt a z y l then G l else 0 := by
  by_cases hd : a ∣ z
  · obtain ⟨hy,hl⟩ := address ha hz hu hd
    rw [if_pos hd,Finset.sum_eq_single_of_mem _ hy]
    · rw [Finset.sum_eq_single_of_mem _ hl]
      · exact (if_pos (show matchAt a z (Nat.log 2 a) (z/a) from ⟨rfl,Nat.mul_div_cancel' hd⟩)).symm
      intro l _ hn
      exact if_neg fun h => hn (Nat.eq_of_mul_eq_mul_left ha (h.2.trans (Nat.mul_div_cancel' hd).symm))
    intro y _ hn
    exact Finset.sum_eq_zero fun l _ => if_neg fun h => hn h.1.symm
  rw [if_neg hd]
  exact (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ =>
    if_neg fun h => hd ⟨l,h.2.symm⟩).symm

end RigidTwo.TagDyad
end

/- Upstream section TagRemoval. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MasterCrt

namespace RigidTwo.TagRemoval

open RigidTwo.TagChoice RigidTwo.MarkPoint

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {z : ℕ}

set_option maxHeartbeats 850000 in
theorem marks_eq (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) (i : ↥I) (hz : product f ∣ z) :
    marks (P i) (z / (f i).val) = marks (P i) (z / product f) := by
  let T := (Finset.univ : Finset ↥I).erase i
  let r := ∏ j ∈ T, (f j).val
  have he : product f = (f i).val * r :=
    (Finset.mul_prod_erase Finset.univ (fun j => (f j).val) (Finset.mem_univ i)).symm
  have ht := hp _ i.property _ (f i).property
  have hdiv : z / (f i).val = r * (z / product f) := by
    have hh := Nat.mul_div_cancel' hz
    conv_lhs => lhs; rw [← hh]
    rw [he,mul_assoc,Nat.mul_div_cancel_left _ ht.pos]
  rw [hdiv]
  ext q
  simp only [marks,Finset.mem_filter]
  refine ⟨fun ⟨hq,h⟩ => ⟨hq,?_⟩,fun ⟨hq,h⟩ => ⟨hq,dvd_mul_of_dvd_right h r⟩⟩
  have hq' := hp _ i.property q hq
  refine (hq'.dvd_mul.mp h).resolve_left ?_
  intro h'
  obtain ⟨j,hj,hqj⟩ := (hq'.prime.dvd_finsetProd_iff (fun j => (f j).val)).mp h'
  have hn := (Finset.mem_erase.mp hj).1
  have hj' := hp _ j.property _ (f j).property
  have he' := ((Nat.dvd_prime hj').mp hqj).resolve_left hq'.ne_one
  exact Finset.disjoint_left.mp (hd j.property i.property (fun e => hn (Subtype.ext e)))
    (f j).property (he' ▸ hq)

set_option maxHeartbeats 850000 in
noncomputable def L (I : Finset ℕ) (P : ℕ → Finset ℕ) (x : ℕ) : ℝ :=
  ∏ i : ↥I, (1 + (ω (P i) x : ℝ))

set_option maxHeartbeats 850000 in
theorem one_le (I : Finset ℕ) (P : ℕ → Finset ℕ) (x : ℕ) : 1 ≤ L I P x :=
  Finset.one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (Nat.cast_nonneg _))

set_option maxHeartbeats 850000 in
noncomputable def piece (S : Finset ℕ) (z q : ℕ) : ℝ :=
  if q ∣ z then 1 / (1 + (ω S (z/q) : ℝ)) else 0

set_option maxHeartbeats 850000 in
theorem term_eq (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) (z : ℕ) :
    (∏ i : ↥I, piece (P i) z (f i).val) =
      if product f ∣ z then 1 / L I P (z / product f) else 0 := by
  by_cases hz : product f ∣ z
  · rw [if_pos hz,L,one_div,← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [piece,if_pos ((TagChoice.dvd_iff hp hd f).mp hz i),one_div,ω,ω,marks_eq hp hd f i hz]
  rw [if_neg hz]
  obtain ⟨i,hi⟩ := not_forall.mp (mt (TagChoice.dvd_iff hp hd f).mpr hz)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end RigidTwo.TagRemoval
end

/- Upstream section TagExpand. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MasterCrt

namespace RigidTwo.TagExpand

open RigidTwo.TagChoice RigidTwo.TagRemoval RigidTwo.MarkPoint RigidTwo.MarkLoss

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
theorem formula (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (z : ℕ) :
    Z I P z = ∑ f : Tags I P, if product f ∣ z then 1 / L I P (z / product f) else 0 := by
  have he (S : Finset ℕ) : localZ S z = ∑ p : ↥S, piece S z p.val := by
    rw [localZ,marks,Finset.sum_filter]
    exact (Finset.sum_attach S (piece S z)).symm
  rw [Z,← Finset.prod_attach]
  simp only [he]
  refine (Fintype.prod_sum (κ := fun i : ↥I => ↥(P i)) (fun i p => piece (P i) z p.val)).trans ?_
  exact Finset.sum_congr rfl fun f _ => term_eq hp hd f z

end RigidTwo.TagExpand
end

/- Upstream section TagPoint. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MasterCrt

namespace RigidTwo.TagPoint

open RigidTwo.TagChoice RigidTwo.TagRemoval RigidTwo.TagDyad RigidTwo.MarkLoss

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {b z : ℕ} {G : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem identity (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l) (hz : 1 ≤ z) (hu : z < 2^b)
    (D B : ℝ) :
    G z * Z I P z * D * B =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), G l / L I P l *
        ∑ f : Tags I P, if matchAt (product f) z y l then D*B else 0 := by
  rw [TagExpand.formula hp hd,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs =>
    arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.range b)]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Eq.trans ?_ ((TagDyad.sum (TagChoice.positive hp f) hz hu
    (fun l => G l / L I P l * (D*B))).trans ?_)
  · by_cases hf : product f ∣ z
    · rw [if_pos hf,if_pos hf]
      have he := hg f (z / product f)
      rw [Nat.mul_div_cancel' hf] at he
      rw [he]
      ring
    simp [hf]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_ite,mul_zero]

end RigidTwo.TagPoint
end

/- Upstream section TagRect. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MasterCrt

namespace RigidTwo.TagRect

open RigidTwo.TagChoice RigidTwo.TagRemoval RigidTwo.TagDyad RigidTwo.MarkLoss

set_option maxHeartbeats 850000 in
noncomputable def vector (I : Finset ℕ) (P : ℕ → Finset ℕ) (S T : Finset ℕ)
    (D B : ℕ → ℝ) (y l : ℕ) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, ∑ f : Tags I P,
    if matchAt (product f) (u*v-1) y l then D u * B v else 0

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {b y l : ℕ} {G D B : ℕ → ℝ} {A : ℝ}

set_option maxHeartbeats 850000 in
private theorem swap (U V : Finset ℕ) (W : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W v, f u v w) =
      ∑ v ∈ V, ∑ w ∈ W v, ∑ u ∈ U, f u v w := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_comm

set_option maxHeartbeats 850000 in
theorem identity (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v-1 ∧ u*v-1 < 2^b) (D B : ℕ → ℝ) :
    (∑ u ∈ S, ∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v) =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), G l / L I P l *
        vector I P S T D B y l := by
  let F (u v y l : ℕ) := G l / L I P l *
    ∑ f : Tags I P, if matchAt (product f) (u*v-1) y l then D u * B v else 0
  let W (y : ℕ) := Finset.Icc 1 (2^b/2^y)
  have he (u : ℕ) (hu' : u ∈ S) :
      (∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v) =
        ∑ y ∈ Finset.range b, ∑ l ∈ W y, ∑ v ∈ T, F u v y l := by
    refine Eq.trans ?_ (swap T (Finset.range b) W (F u))
    exact Finset.sum_congr rfl fun v hv =>
      TagPoint.identity hp hd hg (hu u hu' v hv).1 (hu u hu' v hv).2 _ _
  rw [Finset.sum_congr rfl he,swap S (Finset.range b) W (fun u y l => ∑ v ∈ T, F u v y l)]
  simp only [F,W,vector,Finset.mul_sum]

set_option maxHeartbeats 850000 in
theorem support (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, |G (u*v-1)| ≤ A)
    (hv : vector I P S T D B y l ≠ 0) : |G l / L I P l| ≤ A := by
  have hh : |G l| ≤ A := by
    by_contra hn
    refine hv (Finset.sum_eq_zero fun u h => Finset.sum_eq_zero fun v h' =>
      Finset.sum_eq_zero fun f _ => if_neg ?_)
    intro hx
    apply hn
    rw [← hg f l,hx.2]
    exact hu u h v h'
  have hl := TagRemoval.one_le I P l
  rw [abs_div,abs_of_nonneg (zero_le_one.trans hl)]
  exact (div_le_self (abs_nonneg _) hl).trans hh

end RigidTwo.TagRect
end

/- Upstream section PairTags. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairTags

open RigidTwo.BandGrid RigidTwo.BandFamily RigidTwo.TagChoice RigidTwo.TagDyad RigidTwo.MasterCrt

set_option maxHeartbeats 850000 in
def tags (I : Finset ℕ) (P : ℕ → Finset ℕ) (y : ℕ) :=
  (Finset.univ.filter fun f : Tags I P => Nat.log 2 (product f) = y).image product

variable {K b y : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
theorem bounds (h : Family K b I P) (hg : 244 ≤ g K b) (y : ℕ) :
    ∀ a ∈ tags I P y, 0 < a ∧ 2^y ≤ a ∧ a < 2*2^y ∧
      ∀ p : ℕ, p.Prime → p ∣ a → b^24 < p := by
  intro a ha
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  have hp : ∀ i ∈ I, Primes (P i) := fun i hi q h' => (Finset.mem_filter.mp (h.band i hi h')).2
  have hpos := TagChoice.positive hp f
  rw [← (Finset.mem_filter.mp hf).2,← pow_succ']
  refine ⟨hpos,Nat.pow_log_le_self _ hpos.ne',Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  intro p hprime hd
  obtain ⟨i,_,hi⟩ := (hprime.prime.dvd_finsetProd_iff (fun j => (f j).val)).mp hd
  have he := ((Nat.dvd_prime (hp _ i.property _ (f i).property)).mp hi).resolve_left hprime.ne_one
  rw [he]
  exact (BandSize.lower (K := K) (b := b) (C := 24) hg i).2.trans_lt
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band _ i.property (f i).property)).1).1

set_option maxHeartbeats 850000 in
theorem vector (h : Family K b I P) (hg : 1 ≤ g K b) (D B : ℕ → ℝ)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (y l : ℕ) :
    TagRect.vector I P S T D B y l =
      ∑ a ∈ tags I P y, PairFiber.F S T D B a l := by
  have hp : ∀ i ∈ I, Primes (P i) := fun i hi q h' => (Finset.mem_filter.mp (h.band i hi h')).2
  have ht := TagChoice.injective hp (BandFamily.disjoint h hg)
  rw [tags,Finset.sum_image ht.injOn,TagRect.vector]
  unfold PairFiber.F
  rw [Finset.sum_comm (s := Finset.univ.filter _)]
  refine Finset.sum_congr rfl fun u h1 => ?_
  rw [Finset.sum_comm (s := Finset.univ.filter _)]
  refine Finset.sum_congr rfl fun v h2 => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  have he : product f * l = u*v-1 ↔ u*v = 1+product f*l := by
    have := hu u h1 v h2
    omega
  simp only [matchAt,he,ite_and]

end RigidTwo.PairTags
end

/- Upstream section PairPrice. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairPrice

variable {N Y J b : ℕ}

set_option maxHeartbeats 850000 in
theorem price (hb : 32 ≤ b) (hY : 0 < Y) (hj : J = 2*N/Y) (hh : Real.log J ≤ b) :
    4*(Y:ℝ)^2/↑(b^24:ℕ) * (((b:ℝ)^4)^2 * (2*J*(1+Real.log J)^4)) ≤
      (N:ℝ)*Y/(b:ℝ)^10 / 2 := by
  have hb' : (32:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hu : (J:ℝ) * Y ≤ 2*(N:ℝ) := by
    exact_mod_cast (show J*Y ≤ 2*N by rw [hj]; exact Nat.div_mul_le_self _ _)
  have hc : 0 ≤ Real.log J := by
    by_cases h : J = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ J by omega))
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log J)
    (show 1+Real.log J ≤ 2*(b:ℝ) by linarith) 4
  have hx : (512:ℝ) ≤ (b:ℝ)^2 := by nlinarith only [hb']
  rw [Nat.cast_pow]
  calc
    _ ≤ 4*(Y:ℝ)^2/(b:ℝ)^24 * (((b:ℝ)^4)^2 * (2*J*(2*(b:ℝ))^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)) (by positivity)
    _ = (J* (Y:ℝ)) * (128*Y/(b:ℝ)^12) := by field_simp; ring
    _ ≤ (2*(N:ℝ)) * (128*Y/(b:ℝ)^12) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = 512 * ((N:ℝ)*Y/(2*(b:ℝ)^12)) := by ring
    _ ≤ (b:ℝ)^2 * ((N:ℝ)*Y/(2*(b:ℝ)^12)) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by field_simp

end RigidTwo.PairPrice
end

/- Upstream section PairShort. -/
section
namespace RigidTwo.PairShort

private theorem axis_mul {H V N k Y : ℕ} (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V) :
    (2*H)^2 * Y ≤ 2*N := by
  have hp : 2*Y ≤ (2:ℕ)^(2*k) := calc
    _ ≤ 2*2^k := Nat.mul_le_mul_left 2 hY
    _ = (2:ℕ)^(k+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = 2 * ((2*Y)*(H*H)) := by ring
    _ ≤ 2 * (2^(2*k)*(H*H)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hp)
    _ = 2 * (H*(2^(2*k)*H)) := by ring
    _ ≤ 2 * (H*V) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H hs)
    _ ≤ _ := Nat.mul_le_mul_left 2 hN

theorem min_mul {H V N k Y : ℕ} (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H) :
    (2*min H V)^2 * Y ≤ 2*N := by
  rcases hs with hs | hs
  · exact (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2 (min_le_left H V)) 2)).trans (axis_mul hY hk hN hs)
  · have hN' : V*H ≤ N := by simpa only [mul_comm V H] using hN
    exact (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2 (min_le_right H V)) 2)).trans (axis_mul hY hk hN' hs)

theorem bound {H V N k Y : ℕ} (hY0 : 0 < Y) (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H) :
    (2*H)^2 ≤ 2*N/Y ∨ (2*V)^2 ≤ 2*N/Y := by
  have hh := (Nat.le_div_iff_mul_le hY0).mpr (min_mul hY hk hN hs)
  rcases le_total H V with h | h
  · exact Or.inl (by simpa only [min_eq_left h] using hh)
  · exact Or.inr (by simpa only [min_eq_right h] using hh)

end RigidTwo.PairShort
end

/- Upstream section PairCost. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairCost

open RigidTwo.BandFamily RigidTwo.BandGrid RigidTwo.PairTags RigidTwo.PairOverlap RigidTwo.PairFiber

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ} {K b k y H V N : ℕ}

set_option maxHeartbeats 850000 in
theorem bound (hb : 32 ≤ b) (hN : 2*N = 2^b)
    (h : Family K b I P) (hg : 244 ≤ g K b) (hk : 2 ≤ k) (hy : y ≤ k)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4) :
    |(∑ l ∈ Finset.Icc 1 (2*N/2^y), (TagRect.vector I P S T D B y l)^2) -
      off (tags I P y) (2*N/2^y) (F S T D B)| ≤
        (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10 / 2 := by
  let J := 2*N/2^y
  have hh : Real.log J ≤ b := by
    by_cases h0 : J = 0
    · simp [h0]
    have hj : J ≤ 2^b := (Nat.div_le_self _ _).trans_eq hN
    have hu := Real.log_le_log (by positivity : 0 < (J:ℝ)) (Nat.cast_le.mpr hj)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hu
    exact hu.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2)
  have he (l : ℕ) := PairTags.vector h (by omega : 1 ≤ g K b) D B (S := S) (T := T)
    (fun u hu v hv' => Nat.mul_pos (Finset.mem_Icc.mp (hs hu)).1 (Finset.mem_Icc.mp (ht hv')).1) y l
  simp_rw [he]
  have ha (a : ℕ) (ha : a ∈ tags I P y) :
      0 < a ∧ a ≤ 2*2^y ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^24 < p := by
    obtain ⟨hl,_,hu,hp⟩ := PairTags.bounds h hg y a ha
    exact ⟨hl,hu.le,hp⟩
  refine le_trans ?_ (PairPrice.price hb (by positivity : 0 < (2:ℕ)^y) rfl hh)
  refine PairOverlap.bound (Nat.one_le_pow _ _ (by omega)) ha
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by positivity))) ?_
  intro a _
  rcases PairShort.bound (by positivity : 0 < (2:ℕ)^y)
    (Nat.pow_le_pow_right (by decide) hy) hk hv hx with hu|hu
  · exact PairFiber.bound hd hs (by positivity) hu a
  · simp_rw [PairFiber.swap S T D B a]
    exact PairFiber.bound (fun v hv' u hu' => by rw [mul_comm]; exact hd u hu' v hv')
      ht (by positivity) hu a

end RigidTwo.PairCost
end

/- Upstream section TagCauchy. -/
section
open scoped BigOperators

namespace RigidTwo.TagCauchy

theorem bound (J : Finset ℕ) (G U : ℕ → ℝ) {A C : ℝ} (hA : 0 ≤ A)
    (hG : ∀ l ∈ J, U l ≠ 0 → |G l| ≤ A) (hU : (∑ l ∈ J, (U l)^2) ≤ C) :
    (∑ l ∈ J, G l * U l)^2 ≤ (J.card : ℝ) * A^2 * C := by
  have hpoint (l : ℕ) (hl : l ∈ J) : (G l * U l)^2 ≤ A^2 * (U l)^2 := by
    by_cases hz : U l = 0
    · simp [hz]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (G l)) hA).mpr (hG l hl hz)
  calc
    _ ≤ (J.card : ℝ) * ∑ l ∈ J, (G l * U l)^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun l => G l * U l)
    _ ≤ (J.card : ℝ) * ∑ l ∈ J, A^2 * (U l)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = (J.card : ℝ) * A^2 * ∑ l ∈ J, (U l)^2 := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end RigidTwo.TagCauchy
end

/- Upstream section TagPrice. -/
section
open scoped BigOperators

namespace RigidTwo.TagPrice

theorem bound {N Y b : ℕ} (G U : ℕ → ℝ) {A : ℝ} (hb : 0 < b) (hY : 0 < Y) (hA : 0 ≤ A)
    (hG : ∀ l ∈ Finset.Icc 1 (2*N/Y), U l ≠ 0 → |G l| ≤ A)
    (hU : (∑ l ∈ Finset.Icc 1 (2*N/Y), (U l)^2) ≤ (N:ℝ)*Y/(b:ℝ)^10) :
    |∑ l ∈ Finset.Icc 1 (2*N/Y), G l*U l| ≤ 2*(N:ℝ)*A/(b:ℝ)^5 := by
  let J := Finset.Icc 1 (2*N/Y)
  have hc : J.card = 2*N/Y := by simp only [J, Nat.card_Icc, Nat.add_sub_cancel]
  have hc' : (J.card : ℝ) * (Y : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast ((Nat.le_div_iff_mul_le hY).mp hc.le)
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hC := TagCauchy.bound J G U hA hG hU
  have hR : 0 ≤ 2*(N:ℝ)*A/(b:ℝ)^5 := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hR).mp
  rw [sq_abs]
  calc
    _ ≤ (J.card:ℝ) * A^2 * ((N:ℝ)*Y/(b:ℝ)^10) := hC
    _ = ((J.card:ℝ) * (Y:ℝ)) * ((N:ℝ)*A^2/(b:ℝ)^10) := by ring
    _ ≤ (2 * (N:ℝ)) * ((N:ℝ)*A^2/(b:ℝ)^10) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 2 * (((N:ℝ)*A/(b:ℝ)^5)^2) := by
      rw [div_pow, ← pow_mul, show 5*2 = 10 by decide]
      ring
    _ ≤ 4 * (((N:ℝ)*A/(b:ℝ)^5)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show (2:ℕ) ≤ 4 by decide) : (2:ℝ) ≤ 4) (sq_nonneg _)
    _ = _ := by ring

end RigidTwo.TagPrice
end

/- Upstream section TagBound. -/
section
open scoped BigOperators Classical
open Filter RigidTwo.MasterCrt

namespace RigidTwo.TagBound

open RigidTwo.TagChoice RigidTwo.TagRemoval RigidTwo.TagRect RigidTwo.MarkLoss

set_option maxHeartbeats 850000 in
def Energy (N b : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) (S T : Finset ℕ)
    (D B : ℕ → ℝ) : Prop :=
  ∀ y ∈ Finset.range b,
    (∑ l ∈ Finset.Icc 1 (2*N/2^y), (vector I P S T D B y l)^2) ≤
      (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {N b : ℕ} {G D B : ℕ → ℝ} {A : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (hb : 0 < b) (hN : 2*N = 2^b) (ha : 0 ≤ A)
    (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v-1 ∧ u*v-1 < 2^b)
    (hf : ∀ u ∈ S, ∀ v ∈ T, |G (u*v-1)| ≤ A)
    (he : Energy N b I P S T D B) :
    |∑ u ∈ S, ∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v| ≤
      (b:ℝ)*(2*(N:ℝ)*A/(b:ℝ)^5) := by
  rw [TagRect.identity hp hd hg hu,← hN]
  have hv (y : ℕ) (hy : y ∈ Finset.range b) :=
    TagPrice.bound (fun l => G l / L I P l) (vector I P S T D B y) hb
      (by positivity : 0 < (2:ℕ)^y) ha (fun _ _ h => TagRect.support hg hf h) (he y hy)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end RigidTwo.TagBound
end

/- Upstream section PairEnergy. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairEnergy

open RigidTwo.BandFamily RigidTwo.BandGrid RigidTwo.PairTags RigidTwo.PairOverlap RigidTwo.PairFiber

set_option maxHeartbeats 850000 in
noncomputable def main (A S T : Finset ℕ) (D B : ℕ → ℝ) :=
  ∑ x ∈ good A, PairDet.value S T D B x.1 x.2

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ} {K b k H V N : ℕ}

set_option maxHeartbeats 850000 in
theorem bound (hb : 32 ≤ b) (hN : 2*N = 2^b)
    (h : Family K b I P) (hg : 244 ≤ g K b) (hk : 2 ≤ k)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ 2*N)
    (hy : ∀ y, (tags I P y).Nonempty → y ≤ k)
    (he : ∀ y ∈ Finset.range b, (tags I P y).Nonempty →
      main (tags I P y) S T D B ≤ (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10 / 2) :
    TagBound.Energy N b I P S T D B := by
  intro y hby
  by_cases hA : (tags I P y).Nonempty
  swap
  · have hh (l : ℕ) : TagRect.vector I P S T D B y l = 0 := by
      rw [PairTags.vector h (by omega) D B (fun u h1 v h2 => (hu u h1 v h2).1.le),
        Finset.not_nonempty_iff_eq_empty.mp hA,Finset.sum_empty]
    simp only [hh,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    positivity
  have hoff : off (tags I P y) (2*N/2^y) (F S T D B) = main (tags I P y) S T D B := by
    refine Finset.sum_congr rfl fun x h' => ?_
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp h'
    obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hp
    obtain ⟨ha',hl,_,_⟩ := PairTags.bounds h hg y x.1 ha
    refine PairDet.sum ha' (PairTags.bounds h hg y x.2 hb').1 hc ?_
    intro u h1 v h2
    obtain ⟨h3,h4⟩ := hu u h1 v h2
    refine ⟨h3,lt_of_le_of_lt ((Nat.sub_le _ _).trans h4) ?_⟩
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hl)
    rw [mul_comm (2^y)]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hc := (abs_le.mp (PairCost.bound hb hN h hg hk (hy y hA) hs ht hv hx hd)).2
  rw [hoff] at hc
  linarith only [hc,he y hby hA]

end RigidTwo.PairEnergy
end

/- Upstream section ArcSums. -/
section
open scoped BigOperators Classical

namespace RigidTwo.ArcSums

open RigidTwo.ArcSplit RigidTwo.PairOverlap
variable {G : ℕ} [NeZero G] {Y : ℕ} {A S T : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
noncomputable def total (U : Finset (ZMod G)) (Y : ℕ) (E : Finset (ℕ × ℕ))
    (S T : Finset ℕ) (D B : ℕ → ℝ) :=
  ∑ x ∈ E, value U Y S T D B x.1 x.2

set_option maxHeartbeats 850000 in
def bad (A : Finset ℕ) := (A ×ˢ A).filter fun x => ¬ x.1.Coprime x.2

set_option maxHeartbeats 850000 in
theorem split (U : Finset (ZMod G)) (D B : ℕ → ℝ) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (hG : 2*Y < G) :
    (PairEnergy.main A S T D B : ℂ) =
      total U Y (A ×ˢ A) S T D B - total U Y (bad A) S T D B +
        total (Finset.univ \ U) Y (good A) S T D B := by
  have he : total U Y (good A) S T D B + total U Y (bad A) S T D B =
      total U Y (A ×ˢ A) S T D B := Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← he,add_sub_cancel_right,total,total,← Finset.sum_add_distrib,PairEnergy.main,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
  exact (ArcSplit.split U D B (ha _ hl) (ha _ hr) h hG).symm

set_option maxHeartbeats 850000 in
theorem bound (U : Finset (ZMod G)) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (hG : 2*Y < G) :
    PairEnergy.main A S T D B ≤
      ‖total U Y (A ×ˢ A) S T D B‖ + ‖total U Y (bad A) S T D B‖ +
      ‖total (Finset.univ \ U) Y (good A) S T D B‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,split U D B ha h hG]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

end RigidTwo.ArcSums
end

/- Upstream section ArcNodes. -/
section
namespace RigidTwo.ArcNodes

set_option maxHeartbeats 650000 in
def width (G Z Y : ℕ) : ℕ :=
  2*G*Z/Y

set_option maxHeartbeats 650000 in
def centers (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ Finset.range Q).filter (fun z => z.2 < z.1 ∧ z.2.Coprime z.1)

set_option maxHeartbeats 650000 in
def offsets (R : ℕ) : Finset ℤ :=
  Finset.Icc (-(R:ℤ)) (R:ℤ)

set_option maxHeartbeats 650000 in
def major (Q Z Y G : ℕ) : Finset (ZMod G) :=
  (centers Q ×ˢ offsets (width G Z Y)).image
    (fun z => (↑(G/z.1.1*z.1.2:ℕ) : ZMod G) + (z.2 : ZMod G))

set_option maxHeartbeats 650000 in
theorem mem_major {Q Z Y G : ℕ} {j : ZMod G} :
    j ∈ major Q Z Y G ↔
      ∃ (q c : ℕ) (r : ℤ), 1 ≤ q ∧ q ≤ Q ∧ c < q ∧ c.Coprime q ∧
        |r| ≤ (width G Z Y : ℤ) ∧ j = (↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G) := by
  constructor
  · intro hj
    obtain ⟨⟨⟨q, c⟩, r⟩, hs, he⟩ := Finset.mem_image.mp hj
    obtain ⟨hc, hr⟩ := Finset.mem_product.mp hs
    obtain ⟨hqc, hlt, hcop⟩ := Finset.mem_filter.mp hc
    obtain ⟨hq, _⟩ := Finset.mem_product.mp hqc
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    exact ⟨q, c, r, hq1, hqQ, hlt, hcop, abs_le.mpr (Finset.mem_Icc.mp hr), he.symm⟩
  · rintro ⟨q, c, r, hq1, hqQ, hlt, hcop, hr, he⟩
    refine Finset.mem_image.mpr ⟨((q,c),r), Finset.mem_product.mpr ⟨?_, ?_⟩, he.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq1,hqQ⟩, Finset.mem_range.mpr (hlt.trans_le hqQ)⟩, hlt, hcop⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp hr)

set_option maxHeartbeats 650000 in
private theorem card_centers (Q : ℕ) : (centers Q).card ≤ Q^2 := by
  unfold centers
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_range, pow_two]

set_option maxHeartbeats 650000 in
private theorem card_offsets (R : ℕ) : (offsets R).card = 2*R+1 := by
  rw [offsets, Int.card_Icc]
  omega

set_option maxHeartbeats 650000 in
theorem card_bound (Q Z Y G : ℕ) : (major Q Z Y G).card ≤ Q^2*(2*width G Z Y+1) := by
  unfold major
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, card_offsets]
  exact Nat.mul_le_mul_right _ (card_centers Q)

set_option maxHeartbeats 650000 in
theorem bound {G Q Z Y : ℕ} (hY : 0 < Y) (_hQ : 1 ≤ Q) (hZ : 1 ≤ Z) (hYG : Y ≤ G) :
    ((major Q Z Y G).card : ℝ) / (G:ℝ) ≤ 5*(Q:ℝ)^2*(Z:ℝ)/(Y:ℝ) := by
  let R := width G Z Y
  have hc : ((major Q Z Y G).card : ℝ) ≤ (Q:ℝ)^2*(2*(R:ℝ)+1) := by
    exact_mod_cast card_bound Q Z Y G
  have hR : (R:ℝ)*(Y:ℝ) ≤ 2*(G:ℝ)*(Z:ℝ) := by
    exact_mod_cast (show R*Y ≤ 2*G*Z from Nat.div_mul_le_self (2*G*Z) Y)
  have hYZ : (Y:ℝ) ≤ (G:ℝ)*(Z:ℝ) := by
    exact_mod_cast (hYG.trans (Nat.le_mul_of_pos_right G hZ))
  have hWidth : (2*(R:ℝ)+1)*(Y:ℝ) ≤ 5*(G:ℝ)*(Z:ℝ) := by
    nlinarith only [hR, hYZ]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (hY.trans_le hYG)) (Nat.cast_pos.mpr hY)).mpr
  calc
    _ ≤ ((Q:ℝ)^2*(2*(R:ℝ)+1))*(Y:ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = (Q:ℝ)^2*((2*(R:ℝ)+1)*(Y:ℝ)) := by ring
    _ ≤ (Q:ℝ)^2*(5*(G:ℝ)*(Z:ℝ)) := mul_le_mul_of_nonneg_left hWidth (sq_nonneg _)
    _ = _ := by ring

end RigidTwo.ArcNodes
end

/- Upstream section ArcLift. -/
section
namespace RigidTwo.ArcLift

set_option maxHeartbeats 850000 in
def addr (G : ℕ) (z : (ℕ × ℕ) × ℤ) : ZMod G :=
  (↑(G/z.1.1*z.1.2:ℕ) : ZMod G) + (z.2 : ZMod G)

set_option maxHeartbeats 850000 in
private theorem center_mul {G q c : ℕ} (hqG : q ∣ G) :
    (↑(G/q*c:ℕ) : ZMod G) * (q:ZMod G) = 0 := by
  have he : (G/q*c)*q = G*c := calc
    _ = (G/q*q)*c := by ring
    _ = _ := by rw [Nat.div_mul_cancel hqG]
  rw [← Nat.cast_mul, he, Nat.cast_mul, ZMod.natCast_self, zero_mul]

set_option maxHeartbeats 850000 in
private theorem width_small {G Q Z Y q q' : ℕ} (hG : 0 < G)
    (hcut : 4*Q^2*Z < Y) (hq : q ≤ Q) (hq' : q' ≤ Q) :
    2*ArcNodes.width G Z Y*(q*q') < G := by
  let R := ArcNodes.width G Z Y
  have hR : R*Y ≤ 2*G*Z := Nat.div_mul_le_self _ _
  have hqq' : q*q' ≤ Q*Q := Nat.mul_le_mul hq hq'
  have he : (2*R*(q*q'))*Y < G*Y := calc
    _ = (2*(R*Y))*(q*q') := by ring
    _ ≤ (2*(2*G*Z))*(q*q') := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR)
    _ ≤ (2*(2*G*Z))*(Q*Q) := Nat.mul_le_mul_left _ hqq'
    _ = G*(4*Q^2*Z) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hcut hG
  by_contra hn
  exact (not_le_of_gt he) (Nat.mul_le_mul_right Y (le_of_not_gt hn))

set_option maxHeartbeats 850000 in
private theorem zero_of_small_multiple {G : ℕ} {u : ℤ}
    (hu : |u| < (G:ℤ)) (hd : (u : ZMod G) = 0) : u = 0 := by
  by_contra hn
  have hD := (ZMod.intCast_zmod_eq_zero_iff_dvd u G).mp hd
  have hNat := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hD)
  have hlo : (G:ℤ) ≤ |u| := by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hNat
  exact (not_le_of_gt hu) hlo

set_option maxHeartbeats 850000 in
theorem coordinates {G Q Z Y q q' c c' : ℕ} {r r' : ℤ}
    (hG : 0 < G) (hfac : Q.factorial ∣ G) (hcut : 4*Q^2*Z < Y)
    (hq0 : 1 ≤ q) (hqQ : q ≤ Q) (hcq : c < q) (hred : c.Coprime q)
    (hq0' : 1 ≤ q') (hqQ' : q' ≤ Q) (hcq' : c' < q') (hred' : c'.Coprime q')
    (hr : |r| ≤ (ArcNodes.width G Z Y:ℤ)) (hr' : |r'| ≤ (ArcNodes.width G Z Y:ℤ))
    (he : addr G ((q,c),r) = addr G ((q',c'),r')) :
    q = q' ∧ c = c' ∧ r = r' := by
  letI : NeZero G := ⟨hG.ne'⟩
  let R := ArcNodes.width G Z Y
  have hqG := (Nat.dvd_factorial hq0 hqQ).trans hfac
  have hqG' := (Nat.dvd_factorial hq0' hqQ').trans hfac
  change (↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G) =
    (↑(G/q'*c':ℕ) : ZMod G) + (r' : ZMod G) at he
  have hL : (↑(G/q*c:ℕ) : ZMod G) * ((q:ZMod G)*(q':ZMod G)) = 0 := by
    rw [← mul_assoc, center_mul hqG, zero_mul]
  have hR : (↑(G/q'*c':ℕ) : ZMod G) * ((q:ZMod G)*(q':ZMod G)) = 0 := by
    rw [mul_comm (q:ZMod G) (q':ZMod G), ← mul_assoc, center_mul hqG', zero_mul]
  have hmul := congrArg (fun x : ZMod G => x*((q:ZMod G)*(q':ZMod G))) he
  simp only [add_mul, hL, hR, zero_add] at hmul
  have hz : ((↑((r-r')*((q:ℤ)*(q':ℤ))) : ZMod G)) = 0 := by
    push_cast
    rw [sub_mul, sub_eq_zero]
    exact hmul
  have hqq' : 0 ≤ (q:ℤ)*(q':ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hrDiff : |r-r'| ≤ 2*(R:ℤ) := by
    rw [abs_le] at hr hr' ⊢
    change -(R:ℤ) ≤ r ∧ r ≤ (R:ℤ) at hr
    change -(R:ℤ) ≤ r' ∧ r' ≤ (R:ℤ) at hr'
    omega
  have hsmall : |(r-r')*((q:ℤ)*(q':ℤ))| < (G:ℤ) := calc
    _ = |r-r'| * ((q:ℤ)*(q':ℤ)) := by rw [abs_mul, abs_of_nonneg hqq']
    _ ≤ 2*(R:ℤ)*((q:ℤ)*(q':ℤ)) := mul_le_mul_of_nonneg_right hrDiff hqq'
    _ < _ := by exact_mod_cast width_small hG hcut hqQ hqQ'
  have hqq0 : (q:ℤ)*(q':ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)) (by exact_mod_cast (show q' ≠ 0 by omega))
  have hre : r = r' := sub_eq_zero.mp
    ((mul_eq_zero.mp (zero_of_small_multiple hsmall hz)).resolve_right hqq0)
  have hce : (↑(G/q*c:ℕ) : ZMod G) = (↑(G/q'*c':ℕ) : ZMod G) := add_right_cancel (by simpa only [hre] using he)
  have hlt : G/q*c < G := calc
    _ < G/q*q := Nat.mul_lt_mul_of_pos_left hcq (Nat.div_pos (Nat.le_of_dvd hG hqG) hq0)
    _ = _ := Nat.div_mul_cancel hqG
  have hlt' : G/q'*c' < G := calc
    _ < G/q'*q' := Nat.mul_lt_mul_of_pos_left hcq' (Nat.div_pos (Nat.le_of_dvd hG hqG') hq0')
    _ = _ := Nat.div_mul_cancel hqG'
  have hNat : G/q*c = G/q'*c' := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] using congrArg ZMod.val hce
  have hcross : c*q' = c'*q := by
    apply Nat.eq_of_mul_eq_mul_left hG
    calc
      _ = (G/q*q)*(c*q') := by rw [Nat.div_mul_cancel hqG]
      _ = (G/q*c)*(q*q') := by ring
      _ = (G/q'*c')*(q*q') := congrArg (fun x => x*(q*q')) hNat
      _ = (G/q'*q')*(c'*q) := by ring
      _ = _ := by rw [Nat.div_mul_cancel hqG']
  have hqd : q ∣ q' := hred.symm.dvd_of_dvd_mul_left (by rw [hcross]; exact dvd_mul_left _ _)
  have hqd' : q' ∣ q := hred'.symm.dvd_of_dvd_mul_left (by rw [← hcross]; exact dvd_mul_left _ _)
  have hqe : q = q' := Nat.dvd_antisymm hqd hqd'
  refine ⟨hqe, Nat.eq_of_mul_eq_mul_right hq0 ?_, hre⟩
  simpa only [← hqe] using hcross

set_option maxHeartbeats 850000 in
theorem injOn {G Q Z Y : ℕ} (hG : 0 < G) (hfac : Q.factorial ∣ G)
    (hcut : 4*Q^2*Z < Y) :
    Set.InjOn (addr G)
      (↑(ArcNodes.centers Q ×ˢ ArcNodes.offsets (ArcNodes.width G Z Y)) : Set ((ℕ × ℕ) × ℤ)) := by
  rintro ⟨⟨q,c⟩,r⟩ hx ⟨⟨q',c'⟩,r'⟩ hy he
  obtain ⟨hqc, hr⟩ := Finset.mem_product.mp hx
  obtain ⟨hqc', hr'⟩ := Finset.mem_product.mp hy
  obtain ⟨hQ, hlt, hcop⟩ := Finset.mem_filter.mp hqc
  obtain ⟨hQ', hlt', hcop'⟩ := Finset.mem_filter.mp hqc'
  obtain ⟨hq0,hqQ⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hQ).1
  obtain ⟨hq0',hqQ'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hQ').1
  obtain ⟨rfl,rfl,rfl⟩ := coordinates hG hfac hcut hq0 hqQ hlt hcop hq0' hqQ' hlt' hcop'
    (abs_le.mpr (Finset.mem_Icc.mp hr)) (abs_le.mpr (Finset.mem_Icc.mp hr')) he
  rfl

end RigidTwo.ArcLift
end

/- Upstream section ArcBox. -/
section
open scoped BigOperators Classical

namespace RigidTwo.ArcBox

open RigidTwo.ArcGate RigidTwo.ArcSums RigidTwo.ArcNodes

set_option maxHeartbeats 850000 in
abbrev Triple := ℕ × ℕ × ℕ

set_option maxHeartbeats 850000 in
def box (A S T : Finset ℕ) := A ×ˢ (S ×ˢ T)
set_option maxHeartbeats 850000 in
def base (x : Triple) := x.2.1 * x.2.2
set_option maxHeartbeats 850000 in
def num (x : Triple) := x.1 * base x
set_option maxHeartbeats 850000 in
def val (x : Triple) : ℤ := (num x:ℤ) - x.1
set_option maxHeartbeats 850000 in
noncomputable def wt (D B : ℕ → ℝ) (x : Triple) : ℂ := ↑(D x.2.1 * B x.2.2)

variable {G : ℕ} [NeZero G]

set_option maxHeartbeats 850000 in
noncomputable def node (Y : ℕ) (E : Finset Triple) (D B : ℕ → ℝ) (j : ZMod G) : ℂ :=
  ∑ x ∈ E, ∑ y ∈ E, if |(num x:ℤ) - num y| ≤ (Y:ℤ) then
    ZMod.stdAddChar (j * ((val x - val y:ℤ) : ZMod G)) * (wt D B x * wt D B y) else 0

set_option maxHeartbeats 850000 in
theorem swap (A S T : Finset ℕ) (f : Triple → Triple → ℂ) :
    (∑ p ∈ A ×ˢ A, ∑ u ∈ S, ∑ v ∈ T, ∑ r ∈ S, ∑ s ∈ T,
      f (p.2,u,v) (p.1,r,s)) = ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y := by
  simp only [box,Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
theorem grid (A S T : Finset ℕ) (Y : ℕ) (D B : ℕ → ℝ) (U : Finset (ZMod G)) :
    total U Y (A ×ˢ A) S T D B = (∑ j ∈ U, node Y (box A S T) D B j) / (G:ℂ) := by
  let f (x y : Triple) (j : ZMod G) :=
    if |(num x:ℤ) - num y| ≤ (Y:ℤ) then
      ZMod.stdAddChar (j * ((val x - val y:ℤ) : ZMod G)) * (wt D B x * wt D B y) else 0
  change _ = (∑ j ∈ U, ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y j) / (G:ℂ)
  have he : (∑ j ∈ U, ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y j) =
      ∑ x ∈ box A S T, ∑ y ∈ box A S T, ∑ j ∈ U, f x y j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he,← swap A S T (fun x y => ∑ j ∈ U, f x y j)]
  simp only [total,ArcSplit.value,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_
  have hp : phase p.1 p.2 (u*v) (r*s) = val (p.2,u,v) - val (p.1,r,s) := by
    simp only [phase,t,val,num,base,Nat.cast_mul]
    ring
  simp only [ArcSplit.entry, hp, t, f, num, base, Nat.cast_mul, wt, Complex.ofReal_mul]
  split
  · simp only [ArcOrtho.kernel,div_mul_eq_mul_div,Finset.sum_mul,Finset.sum_div]
  · simp

set_option maxHeartbeats 850000 in
theorem rational {Q Z Y : ℕ} (hfac : Q.factorial ∣ G) (hcut : 4*Q^2*Z < Y)
    (A S T : Finset ℕ) (D B : ℕ → ℝ) :
    total (major Q Z Y G) Y (A ×ˢ A) S T D B =
    (∑ z ∈ centers Q, ∑ r ∈ offsets (width G Z Y),
      node Y (box A S T) D B (ArcLift.addr G (z,r))) / (G:ℂ) := by
  rw [grid]
  change (∑ j ∈ (centers Q ×ˢ offsets (width G Z Y)).image (ArcLift.addr G), node Y (box A S T) D B j) / (G:ℂ) = _
  rw [Finset.sum_image (ArcLift.injOn (NeZero.pos G) hfac hcut), Finset.sum_product]

end RigidTwo.ArcBox
end

/- Upstream section ArcCenter. -/
section
namespace RigidTwo.ArcCenter

set_option maxHeartbeats 650000 in
theorem center {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (t : ℤ) :
    ZMod.stdAddChar ((↑(G/q*c:ℕ) : ZMod G) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) := by
  have hcastG : (↑(G/q*c:ℕ) : ZMod G) * (t : ZMod G) =
      (↑((↑(G/q*c:ℕ):ℤ) * t) : ZMod G) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  have hcastq : (c : ZMod q) * (t : ZMod q) = (↑((c:ℤ)*t) : ZMod q) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  rw [hcastG, hcastq, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hG0 : (G:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne G
  have hEq : (↑(G/q:ℕ):ℂ)*(q:ℂ) = (G:ℂ) := by exact_mod_cast Nat.div_mul_cancel hqG
  have hdiv : (↑(G/q:ℕ):ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hEq
    exact hG0 hEq.symm
  rw [← hEq]
  field_simp [hdiv, hq0]

set_option maxHeartbeats 650000 in
theorem shift {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (r t : ℤ) :
    ZMod.stdAddChar (((↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G)) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) *
        ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) := by
  rw [add_mul, AddChar.map_add_eq_mul, center hqG t]

set_option maxHeartbeats 650000 in
theorem address {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (r t : ℤ) :
    ZMod.stdAddChar ((ArcLift.addr G ((q,c),r)) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) *
        ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) :=
  shift hqG r t

end RigidTwo.ArcCenter
end

/- Upstream section ArcWave. -/
section
namespace RigidTwo.ArcWave

theorem eq_exp {G : ℕ} [NeZero G] (r t : ℤ) :
    ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(r:ℂ)*(t:ℂ)/(G:ℂ)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe, Int.cast_mul]
  congr 1
  ring

end RigidTwo.ArcWave
end

/- Upstream section ArcNode. -/
section
open scoped BigOperators Classical

namespace RigidTwo.ArcNode

open RigidTwo.ArcBox
open scoped ComplexConjugate

set_option maxHeartbeats 850000 in
noncomputable def e (z : ℝ) := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (z:ℂ))
set_option maxHeartbeats 850000 in
noncomputable def K (lam w : ℝ) := if |w| ≤ 1 then e (lam*w) else 0
set_option maxHeartbeats 850000 in
noncomputable def form {α : Type} (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (X lam : ℝ) :=
  ∑ x ∈ E, ∑ y ∈ E, f x * conj (f y) * K lam (X * (Real.exp (z x) - Real.exp (z y)))

set_option maxHeartbeats 850000 in
noncomputable def logPt (Y X : ℕ) (x : Triple) := Real.log ((num x:ℝ) / (Y * (X:ℝ)))

variable {G q : ℕ} [NeZero G] [NeZero q]

set_option maxHeartbeats 850000 in
noncomputable def coeff (G q : ℕ) [NeZero G] [NeZero q] (c : ℕ) (r : ℤ)
    (D B : ℕ → ℝ) (x : Triple) :=
  wt D B x * ZMod.stdAddChar ((c:ZMod q) * (val x:ZMod q)) *
    ZMod.stdAddChar ((r:ZMod G) * (-(x.1:ZMod G)))

set_option maxHeartbeats 850000 in
theorem norm_coeff (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (x : Triple) :
    ‖coeff G q c r D B x‖ = |D x.2.1 * B x.2.2| := by
  simp only [coeff,wt,norm_mul,ArcOrtho.norm_char,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]

set_option maxHeartbeats 850000 in
private theorem diff {M : ℕ} [NeZero M] (a b : ZMod M) :
    ZMod.stdAddChar (a-b) = ZMod.stdAddChar a * conj (ZMod.stdAddChar b) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

set_option maxHeartbeats 850000 in
theorem factor (hq : q ∣ G) (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (x y : Triple) :
    ZMod.stdAddChar (ArcLift.addr G ((q,c),r) * ((val x - val y:ℤ):ZMod G)) *
      (wt D B x * wt D B y) =
      coeff G q c r D B x * conj (coeff G q c r D B y) *
      ZMod.stdAddChar ((r:ZMod G) * (((num x:ℤ) - num y:ℤ):ZMod G)) := by
  rw [ArcCenter.address hq,Int.cast_sub,mul_sub,diff]
  have hr : (r:ZMod G) * ((val x - val y:ℤ):ZMod G) =
      ((r:ZMod G) * (-(x.1:ZMod G)) - (r:ZMod G) * (-(y.1:ZMod G))) +
        (r:ZMod G) * (((num x:ℤ) - num y:ℤ):ZMod G) := by
    unfold val
    push_cast
    ring
  rw [hr,AddChar.map_add_eq_mul,diff]
  simp only [coeff,wt,map_mul,Complex.conj_ofReal]
  ring

set_option maxHeartbeats 850000 in
theorem identity {Y X : ℕ} (hY : 0 < Y) (hX : 0 < X) (hq : q ∣ G)
    (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (E : Finset Triple) (hp : ∀ x ∈ E, 0 < num x) :
    node Y E D B (ArcLift.addr G ((q,c),r)) =
      form E (coeff G q c r D B) (logPt Y X) X ((Y:ℝ)*r/G) := by
  have he (x : Triple) (hx : x ∈ E) :
      Real.exp (logPt Y X x) = (num x:ℝ) / (Y * (X:ℝ)) :=
    Real.exp_log (by have := hp x hx; positivity)
  unfold node form
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  have hxy : (X:ℝ) * ((num x:ℝ) / (Y * (X:ℝ)) - (num y:ℝ) / (Y * (X:ℝ))) =
      ((num x:ℝ) - num y) / Y := by field_simp
  have htest : |((num x:ℝ) - num y) / Y| ≤ 1 ↔ |(num x:ℤ) - num y| ≤ (Y:ℤ) := by
    rw [abs_div,abs_of_pos (Nat.cast_pos.mpr hY : (0:ℝ) < Y),div_le_iff₀ (Nat.cast_pos.mpr hY : (0:ℝ) < Y),one_mul]
    norm_cast
  simp only [he x hx,he y hy,hxy,K,htest]
  split
  · rw [factor hq,ArcWave.eq_exp,e]
    congr 2
    push_cast
    have hn : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    field_simp [hn]
  · rw [mul_zero]

end RigidTwo.ArcNode
end

/- Upstream section ArcGrid. -/
section
open scoped BigOperators Classical

namespace RigidTwo.ArcGrid

open scoped ComplexConjugate
variable {M m : ℕ} [NeZero M]

set_option maxHeartbeats 850000 in
noncomputable def freq (m : ℕ) := Finset.Icc (-(m:ℤ)) (m:ℤ)
set_option maxHeartbeats 850000 in
noncomputable def wave (k : ℤ) (j : ZMod M) :=
  ZMod.stdAddChar (j * (-(k:ZMod M)))
set_option maxHeartbeats 850000 in
noncomputable def poly (m : ℕ) (a : ℤ → ℂ) (j : ZMod M) :=
  ∑ k ∈ freq m, a k * wave k j

set_option maxHeartbeats 850000 in
private theorem mean {k : ℤ} (h : |k| < (M:ℤ)) :
    (∑ j : ZMod M, wave k j) / (M:ℂ) = if k = 0 then 1 else 0 := by
  have he : -(k:ZMod M) = 0 ↔ k = 0 := by
    rw [neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hd
      by_contra hn
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
      have hh' : (M:ℤ) ≤ |k| := by simpa using Int.ofNat_le.mpr hh
      omega
    · rintro rfl
      exact dvd_zero _
  change ArcOrtho.kernel Finset.univ (-(k:ZMod M)) = _
  rw [ArcOrtho.full]
  simp only [he]

set_option maxHeartbeats 850000 in
theorem average (h : 2*m < M) (a : ℤ → ℂ) :
    (∑ j : ZMod M, poly m a j) / (M:ℂ) = a 0 := by
  unfold poly
  rw [Finset.sum_comm,Finset.sum_div]
  have h0 : (0:ℤ) ∈ freq m := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have he (k : ℤ) (hk : k ∈ freq m) : |k| < (M:ℤ) := by
    have := Finset.mem_Icc.mp hk
    rw [abs_lt]
    omega
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · rw [← Finset.mul_sum,mul_div_assoc,mean (he _ h0),if_pos rfl,mul_one]
  intro k hk hn
  rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hk),if_neg hn,mul_zero]

set_option maxHeartbeats 850000 in
theorem inner (h : 2*m < M) (a : ℤ → ℂ) {l : ℤ} (hl : l ∈ freq m) :
    (∑ j : ZMod M, poly m a j * conj (wave l j)) / (M:ℂ) = a l := by
  have he (k : ℤ) (hk : k ∈ freq m) : |k-l| < (M:ℤ) := by
    have := Finset.mem_Icc.mp hk
    have := Finset.mem_Icc.mp hl
    rw [abs_lt]
    omega
  have hu (j : ZMod M) (k : ℤ) : a k * wave k j * conj (wave l j) = a k * wave (k-l) j := by
    rw [mul_assoc]
    unfold wave
    rw [← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,← AddChar.map_add_eq_mul,
      Int.cast_sub]
    congr 2
    ring
  simp only [poly,Finset.sum_mul,hu]
  rw [Finset.sum_comm,Finset.sum_div,Finset.sum_eq_single_of_mem l hl]
  · rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hl),if_pos (sub_self l),mul_one]
  intro k hk hn
  rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hk),if_neg (sub_ne_zero.mpr hn),mul_zero]

set_option maxHeartbeats 850000 in
theorem parseval (h : 2*m < M) (a : ℤ → ℂ) :
    (∑ j : ZMod M, ‖poly m a j‖ ^ 2) / (M:ℝ) = ∑ k ∈ freq m, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,
    ← Complex.mul_conj']
  have he (j : ZMod M) : poly m a j * conj (poly m a j) =
      ∑ k ∈ freq m, (poly m a j * conj (wave k j)) * conj (a k) := by
    conv_lhs => rhs; rw [poly]
    rw [map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  simp only [he]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul,← div_mul_eq_mul_div,inner h a hk]

end RigidTwo.ArcGrid
end

/- Upstream section ArcSin. -/
section
open scoped BigOperators

namespace RigidTwo.ArcSin

set_option maxHeartbeats 650000 in
private noncomputable def base (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(2*Real.pi*θ : ℝ) : ℂ))

set_option maxHeartbeats 650000 in
private theorem base_norm (θ : ℝ) : ‖base θ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

set_option maxHeartbeats 650000 in
private theorem eq_pow (θ : ℝ) (j : ℕ) :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ)) = base θ ^ j := by
  rw [base, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 650000 in
private theorem distance {θ : ℝ} (hθ : |θ| ≤ 1/2) : 4*|θ| ≤ ‖base θ - 1‖ := by
  have he : |2*Real.pi*θ/2| = Real.pi*|θ| := by
    rw [show 2*Real.pi*θ/2 = Real.pi*θ by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hpi : |2*Real.pi*θ/2| ≤ Real.pi / 2 := by
    rw [he, show Real.pi/2 = Real.pi*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left hθ Real.pi_pos.le
  have hs : 2*|θ| ≤ |Real.sin (2*Real.pi*θ/2)| := calc
    _ = 2/Real.pi * |2*Real.pi*θ/2| := by
      rw [he, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin hpi
  rw [base, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = 2*(2*|θ|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

set_option maxHeartbeats 650000 in
theorem length (θ : ℝ) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖ ≤ (L:ℝ) := by
  simp_rw [eq_pow]
  calc
    _ ≤ ∑ j ∈ Finset.range L, ‖base θ ^ j‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_pow, base_norm, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]

set_option maxHeartbeats 650000 in
theorem weighted {θ : ℝ} (hθ : |θ| ≤ 1/2) (L : ℕ) :
    2*|θ| * ‖∑ j ∈ Finset.range L, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖ ≤ 1 := by
  simp_rw [eq_pow]
  let S : ℂ := ∑ j ∈ Finset.range L, base θ ^ j
  change 2*|θ| * ‖S‖ ≤ 1
  have hg := congrArg norm (geom_sum_mul (base θ) L)
  change ‖S * (base θ - 1)‖ = ‖base θ ^ L - 1‖ at hg
  rw [norm_mul] at hg
  have htwo : ‖base θ ^ L - 1‖ ≤ 2 := by
    have hh := norm_sub_le (base θ ^ L) (1:ℂ)
    simpa only [norm_pow, base_norm, one_pow, norm_one, one_add_one_eq_two] using hh
  have hbound : ‖S‖ * (4*|θ|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (distance hθ) (norm_nonneg _)).trans (hg.le.trans htwo)
  calc
    _ = (‖S‖ * (4*|θ|))/2 := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      simpa only [one_mul] using hbound

end RigidTwo.ArcSin
end

/- Upstream section ArcFejer. -/
section
open scoped BigOperators ComplexConjugate

namespace RigidTwo.ArcFejer

set_option maxHeartbeats 650000 in
noncomputable def L (m : ℕ) (θ : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range m, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖^2 / (m:ℝ)

set_option maxHeartbeats 650000 in
theorem nonneg (m : ℕ) (θ : ℝ) : 0 ≤ L m θ :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 650000 in
theorem le_length (m : ℕ) (θ : ℝ) : L m θ ≤ (m : ℝ) := by
  by_cases hm : m = 0
  · subst m
    simp [L]
  unfold L
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).mpr
  rw [← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (ArcSin.length θ m) 2

set_option maxHeartbeats 650000 in
theorem weighted (m : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1/2) :
    4*|θ|^2 * L m θ ≤ 1/(m:ℝ) := by
  let S := ∑ j ∈ Finset.range m, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))
  change 4*|θ|^2*(‖S‖^2/(m:ℝ)) ≤ 1/(m:ℝ)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = (2*|θ| * ‖S‖)^2 := by ring
    _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (by positivity) (ArcSin.weighted hθ m) 2
    _ = 1 := one_pow 2

set_option maxHeartbeats 650000 in
theorem expand (m : ℕ) (θ : ℝ) :
    (L m θ : ℂ) = (∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*((j:ℂ)-(j':ℂ)))) / (m:ℂ) := by
  let k := 2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)
  let f (j : ℕ) := Complex.exp (k*(j:ℂ))
  change (↑(‖∑ j ∈ Finset.range m, f j‖^2 / (m:ℝ)) : ℂ) =
    (∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, Complex.exp (k*((j:ℂ)-(j':ℂ)))) / (m:ℂ)
  have hc (j : ℕ) : conj (f j) = Complex.exp (-(k*(j:ℂ))) := by
    unfold f
    rw [← Complex.exp_conj]
    congr 1
    unfold k
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, Finset.sum_mul]
  apply congrArg (fun z : ℂ => z/(m:ℂ))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [hc]
  change Complex.exp (k*(j:ℂ)) * Complex.exp (-(k*(j':ℂ))) = _
  rw [← Complex.exp_add]
  congr 1
  ring

end RigidTwo.ArcFejer
end
