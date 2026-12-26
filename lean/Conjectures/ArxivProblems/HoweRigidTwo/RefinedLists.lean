import Conjectures.ArxivProblems.HoweRigidTwo.Tags

/-! Remove all exceptional quadratic twists from each preliminary list. -/

open Finset
open scoped BigOperators Classical
namespace RigidTwo.SieveLists
open MasterCrt SieveCoset SievePaid SieveLift SieveClass
open NeighbourClass NeighbourFullNeighbours OldProjection OldPowerImage HitSieve

variable {S W T : Finset ℕ} {a b d Q A E z t Y L total s X width : ℕ}
    {ε : ℝ} {R : ℕ → ℕ}

private theorem avoid {p m : ℕ} (x : (ZMod m)ˣ) (hp : Nat.Prime p)
    (h : (x : ZMod m) = p) : ¬p ∣ m :=
  hp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime _ _).mp (h ▸ x.isUnit))

private theorem avoid_all {p m : ℕ} {K : Subgroup (ZMod Q)ˣ}
    {g : oldGroup (ZMod d)ˣ K E} (he : Eligible W t a m K E g) (hp : p.Prime)
    {u : (ZMod d)ˣ} {v : (ZMod Q)ˣ} {r : (ZMod m)ˣ}
    (hu : (u : ZMod d) = p) (hv : (v : ZMod Q) = p) (hr : (r : ZMod m) = p) :
    ¬p ∣ a^2-1 := by
  obtain ⟨j,k,h,_,_,hj,hk⟩ := he.split
  rw [h]
  intro hbad
  have hjk := (hp.dvd_mul.mp hbad).resolve_right (avoid r hp hr)
  rcases hp.dvd_mul.mp hjk with h'|h'
  · exact avoid u hp hu (h'.trans hj)
  · exact avoid v hp hv (h'.trans hk)

private theorem large (he : R a = SieveSplit.rough (a^2-1) z) :
    ∀ p ∈ (R a).primeFactors, z ≤ p := by
  rw [he,SieveSplit.rough,Nat.primeFactors_prod
    (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)]
  exact fun _ h => (mem_filter.mp h).2.le

private theorem group_bound [NeZero d] [NeZero Q] (K : Subgroup (ZMod Q)ˣ)
    (hindex : (powerImage K E).index ≤ L^2 * Nat.card {y : (ZMod Q)ˣ // y^E = 1}) :
    Fintype.card (oldGroup (ZMod d)ˣ K E) ≤ d * (L^2 * Nat.card {y : (ZMod Q)ˣ // y^E = 1}) := by
  rw [Fintype.card_prod,← Nat.card_eq_fintype_card (α := (ZMod Q)ˣ ⧸ powerImage K E),
    ← Subgroup.index_eq_card]
  exact Nat.mul_le_mul (RoughSize.unit_card d) hindex

set_option maxHeartbeats 650000 in
theorem lists [NeZero d] [∀ a, NeZero (R a)] (hS : Primes S) (hd : small ∣ d) (hc : d.Coprime (modulus S))
    (hE : 0 < E) (hp : ∀ p ∈ S, 2 ^ (p-1).factorization 2 ∣ E)
    (hT : ∀ a ∈ T, 13 < a ∧ a ≤ Y ∧ a ∉ W)
    (hz : 2 < z) (hR : ∀ a ∈ T, R a = SieveSplit.rough (a^2-1) z)
    (h : Lower T d (modulus S) z E 1 L (2*total) Y) (u : ℕ → (ZMod d)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (hwide : 16*E ≤ A) (hsize : (E:ℝ)^2 * ε ≤ s)
    (hW : ∀ i ∈ W, i.Prime ∧ 13 < i ∧ i ≤ X ∧ Residues i ∧ (u i : ZMod d) = i)
    (hrough : ∀ a ∈ T, Squarefree (R a) ∧ (R a).primeFactors.card ≤ width)
    (hlift : ∀ a ∈ T, ∀ i ∈ W, (r a i : ZMod (R a)) = i)
    (budget : Symbols.Budget X s Y z width
      (d * (L^2 * Nat.card {y : (ZMod (modulus S))ˣ // y^E = 1})) total) :
    Lists W T u R r t E A L total S hS s ε := by
  letI : NeZero (modulus S) := ⟨(MasterLaw.squarefree hS).ne_zero⟩
  refine ⟨hwide,hsize,?_⟩
  intro B hB hs hpos v hv m _ _ K hindex g hrep
  obtain ⟨J,hJ,ho,hg⟩ := hrep
  have hprod : (∏ i ∈ J, u i) = g.1 := by
    rw [← hg]
    exact (map_prod (MonoidHom.fst _ _) (labels K E u v) J).symm
  obtain ⟨U,hU,hcU,he⟩ := preliminary (t := t) hS hd hc hE hp hT hz.le hR h K
    hindex g u (fun i hi => (hW i (hB (hJ hi))).2.2.2.2)
    (fun i hi => (hW i (hB (hJ hi))).2.2.2.1) ho hprod
  have hb (i : ℕ) (hi : i ∈ B) : i.Prime ∧ 13 < i ∧ i ≤ X ∧ i % 4 = 1 := by
    obtain ⟨hp',hbig,hsmall,hr,_⟩ := hW _ (hB hi)
    exact ⟨hp',hbig,hsmall,by have := hr.1; omega⟩
  have ha (a : ℕ) (ha : a ∈ U) : 2 ≤ a ∧ a ≤ Y ∧ ∀ i ∈ B, ¬i ∣ a^2-1 := by
    exact ⟨(he a ha).prime.1.two_le,(hT a (hU ha)).2.1,fun i hi =>
      avoid_all (he a ha) (hb i hi).1 (hW _ (hB hi)).2.2.2.2 (hv _ hi)
        (hlift _ (hU ha) _ (hB hi))⟩
  have hr (a : ℕ) (ha : a ∈ U) : Squarefree (R a) ∧ (∀ q ∈ (R a).primeFactors, z ≤ q) ∧
      (R a).primeFactors.card ≤ width ∧ R a ∣ a^2-1 ∧ ∀ i ∈ B, (r a i : ZMod (R a)) = i := by
    have ht := hU ha
    obtain ⟨j,k,hjk,_⟩ := (he a ha).split
    exact ⟨(hrough _ ht).1,large (hR _ ht),(hrough _ ht).2,
      by rw [hjk]; exact Nat.dvd_mul_left _ _,fun i hi => hlift _ ht i (hB hi)⟩
  obtain ⟨V,hV,hcV,hclean⟩ := Symbols.clean_list (labels K E u v) R r budget
    (group_bound K hindex) hs hpos hb hz ha hr hcU
  refine ⟨V,hV.trans hU,hcV,fun a ha => ?_⟩
  have hh := he a (hV ha)
  exact ⟨⟨fun hin => hh.outside (hB hin),hh.prime,hh.paid,hh.lift,hh.split⟩,hclean _ ha⟩

end RigidTwo.SieveLists
