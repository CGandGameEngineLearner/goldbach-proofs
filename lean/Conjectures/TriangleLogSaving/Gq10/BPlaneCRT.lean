import Conjectures.TriangleLogSaving.Gr05.Bank

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 PlaneCRT with its original credits.
-- Pair version of the CRT injection from our GR05 ResiduePool.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineD.PlaneAux
open Crown

def hit (R : Finset (ℤ × ℤ × ℤ)) (z : ℕ × ℕ) (p : ℕ) : Prop :=
  ∃ r ∈ R, (p:ℤ) ∣ r.1 + r.2.1*z.1 + r.2.2*z.2

private def line (p : ℕ) (r : ℤ × ℤ × ℤ) (z : ZMod p × ZMod p) : ZMod p :=
  r.1 + r.2.1*z.1 + r.2.2*z.2

private lemma hit_iff (R : Finset (ℤ × ℤ × ℤ)) (z : ℕ × ℕ) (p : ℕ) :
    hit R z p ↔ ∃ r ∈ R, line p r (z.1,z.2) = 0 := by
  unfold hit line
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_natCast]

def remPair (d : ℕ) (z : ℕ × ℕ) := (z.1 % d,z.2 % d)

lemma reduceHit {s : Finset ℕ} {p : ℕ} (hp : p ∈ s)
    (R : Finset (ℤ × ℤ × ℤ)) (z : ℕ × ℕ) :
    hit R (remPair (qr s) z) p ↔ hit R z p := by
  have h (x : ℕ) : ((x % qr s : ℕ) : ZMod p) = x := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (show p ∣ qr s from dvd_prod_of_mem id hp)]
  rw [hit_iff, hit_iff]
  simp only [remPair,h]

private lemma lineBound {p : ℕ} [Fact p.Prime] (r : ℤ × ℤ × ℤ)
    (w : ZMod p × ZMod p) (hw : line p r w ≠ 0) :
    (univ.filter fun z => line p r z = 0).card ≤ p := by
  unfold line at *
  by_cases h : (r.2.1 : ZMod p) = 0
  · by_cases h' : (r.2.2 : ZMod p) = 0
    · simp [h,h'] at hw
      simp [h,h',hw]
    refine le_trans (b := (univ : Finset (ZMod p)).card) ?_ (by simp [ZMod.card])
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro x hx y hy e
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rw [e] at eq
    exact Prod.ext e (mul_left_cancel₀ h' (add_left_cancel eq))
  refine le_trans (b := (univ : Finset (ZMod p)).card) ?_ (by simp [ZMod.card])
  apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
  intro x hx y hy e
  have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [e] at eq
  exact Prod.ext (mul_left_cancel₀ h (add_left_cancel (add_right_cancel eq))) e

lemma boxes (R : Finset (ℤ × ℤ × ℤ)) (hc : R.card ≤ 130)
    (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (w : ℕ × ℕ) (hw : ∀ p ∈ s, ¬hit R w p)
    (B : Finset (ℕ × ℕ)) (hb : ∀ z ∈ B, z.1 < qr s ∧ z.2 < qr s ∧ ∀ p ∈ s, hit R z p) :
    (B.card : ℝ) ≤ (qr s : ℝ)^2 * ∏ p ∈ s, (130/(p:ℝ)) := by
  let a : s → ℕ := fun p => p.val
  have ha : Pairwise (fun i j => Nat.Coprime (a i) (a j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
      (fun h => hij (Subtype.ext h))
  have he : (∏ i, a i) = qr s := prod_attach s id
  let f := fun z : ℕ => ZMod.prodEquivPi a ha (z : ZMod (∏ i, a i))
  have h (z : ℕ) (p : s) : f z p = (z : ZMod (a p)) := by
    unfold f
    rw [ZMod.prodEquivPi_apply,map_natCast]
  have inj {x y : ℕ} (hx : x < qr s) (hy : y < qr s) (e : f x = f y) : x = y := by
    have ee := (ZMod.prodEquivPi a ha).injective e
    rw [ZMod.natCast_eq_natCast_iff',he,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at ee
    exact ee
  let : ∀ i : s, Fact (a i).Prime := fun i => ⟨hp _ i.property⟩
  let D := fun i : s => R.biUnion fun r => univ.filter fun z => line (a i) r z = 0
  have count (i : s) : (D i).card ≤ 130*a i := by
    refine card_biUnion_le.trans ?_
    apply le_trans (b := ∑ _r ∈ R, a i)
    · refine sum_le_sum fun r hr => lineBound r (w.1,w.2) fun e => ?_
      exact hw _ i.property ((hit_iff ..).mpr ⟨r,hr,e⟩)
    simp only [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  let F := fun z : ℕ × ℕ => fun i : s => (f z.1 i, f z.2 i)
  have bd : B.card ≤ ∏ p ∈ s, 130*p := by
    rw [← prod_attach s (fun p => 130*p)]
    refine le_trans (b := (Fintype.piFinset D).card) ?_ ?_
    · apply card_le_card_of_injOn F
      · intro z hz
        apply Fintype.mem_piFinset.mpr
        intro i
        obtain ⟨r,hr,e⟩ := (hit_iff R z (a i)).mp ((hb z hz).2.2 _ i.property)
        exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,by simpa only [F,h] using e⟩⟩
      intro x hx y hy e
      exact Prod.ext (inj (hb x hx).1 (hb y hy).1 (funext fun i => congrArg Prod.fst (congrFun e i)))
        (inj (hb x hx).2.1 (hb y hy).2.1 (funext fun i => congrArg Prod.snd (congrFun e i)))
    rw [Fintype.card_piFinset]
    exact prod_le_prod fun i _ => count i
  refine le_trans (b := ∏ p ∈ s, 130*(p:ℝ)) (by exact_mod_cast bd) ?_
  rw [qr,Nat.cast_prod,← prod_pow,← prod_mul_distrib]
  exact le_of_eq (prod_congr rfl fun p hpp => by
    have : 0 < p := (hp p hpp).pos
    field_simp)

end EngineD.PlaneAux
